# 算法问题与模型修改 · Algorithm findings and model changes

[中文概览](../README.zh-CN.md) · [English overview](../README.md) · [证明索引 / Proof index](PROOFS.md) · [复现 / Reproduce](#reproduce)

本记录对照论文、有限字长算法和本库的 Lean 证明。**本记录中的修改都发生在本库的算法模型、理想功能或证明条件中。** 每项给出触发条件、处理方法和 Lean 证据。论文已经说明的近似、建模时增加的前提和仍未解决的问题分别标明。时序反例只排除指定的模拟要求，不能据此推断明文泄露。

This log tracks changes in **our Lean models**. Each entry identifies a failing claim or an explicit assumption, our response and the evidence. Some approximations were already documented by the authors. The results concern algorithms and ideal interfaces. They make no claim about deployed software or recovery of plaintext.

| 范围 / Scope | 主要发现 / Findings |
| --- | --- |
| [CrypTen](#crypten) | [ReLU 边界](#ct-01) · [回绕计数](#ct-02) · [份额依赖](#ct-03) · [商的符号](#ct-04) · [Beaver 时序](#ct-05) |
| [CrypTen · 续](#ct-06) | [B2A 位号](#ct-06) · [全域比较](#ct-07) · [符号份额](#ct-08) · [写入冲突](#ct-09) · [连乘顺序](#ct-10) |
| [SEAF](#seaf) | [选择公式](#seaf-01) · [负端点折叠](#seaf-02) · [DReLU 时序](#seaf-03) |
| [GEO](#geo) | [全宽比较](#geo-01) · [压缩位宽](#geo-02) · [MW 输入](#geo-03) · [OT 时序](#geo-04) · [截断点](#geo-05) · [乘积缩放](#geo-06) · [误差界](#geo-07) · [本地移位](#geo-08) · [行记录](#geo-09) |

**如何使用**　复用某项证明前，先核对字长、舍入方式、份额分布和允许披露的时间。标为“保留算法并量化误差”的条目仍可能产生误差。更改理想功能后，上层调用者须接受相同的披露条件。

Before reusing a theorem, check width, rounding, share distributions and disclosure times. A numerical bound still permits error. A change in ideal disclosures also changes the caller’s obligations.

<a id="crypten"></a>
## CrypTen

[补充材料算法 1 / Supplement Algorithm 1](https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=2) · [比较与激活函数 / Comparisons and activations](https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=4) · [算子表](CRYPTEN.zh-CN.md) · [Operator map](CRYPTEN.md)

<a id="ct-01"></a>
### CT-01 · ReLU 在最小负数处选错分支 / ReLU at the signed minimum

**改写定宽选择条件**　数学式 `x · [x > 0]` 正确。若用 64 位差值 `0 − x` 的最高位判断 `x > 0`，取 `x = −2^63` 时，取负后仍为该负数，选择位变成 1，输出 `−2^63`，期望为 0。

**库中处理**　保留严格比较版本并排除最小负数。组合层改用 `x · (1 − MSB(x))`，对所有 64 位输入正确。零点的选择位变了，乘积仍为零。原有的 `x < y` 和两数极值仍要求减法无有符号溢出，有符号绝对值仍需排除最小负数。另见 [CT-07 的全域比较变体](#ct-07)。

**Fixed-width selector change**　The strict mathematical formula is valid. The sign of `0 − x` misclassifies `−2^63`. The layer uses the sign of `x` directly. This proves ReLU on every word. Subtraction-based comparisons and signed absolute value keep their own range conditions.

**Lean**　[`CrypTen.Logic.strict_formula` · `min_counterexample` · `same_product`](../MpcUC/CrypTen/Logic.lean) · [`CrypTen.Activation.strict_signed` · `relu_signed_output` · `abs_signed`](../MpcUC/CrypTen/Activation.lean) · [`CrypTen.Compare.signed`](../MpcUC/CrypTen/Compare.lean) · [`CrypTen.Extremum.signed`](../MpcUC/CrypTen/Mux.lean)

<a id="ct-02"></a>
### CT-02 · 省略回绕比较会改变计数 / Skipping the wrap comparison

**保留算法并量化误差**　补充材料算法 1 已讨论将比较位 `η` 置零的近似。8 位输入份额 `(1,0)`、掩码份额 `(255,0)` 的真实回绕计数为 0，省略比较后得到 1。

**库中处理**　精确版本保留理想比较。对省略比较的版本，在均匀掩码下证明计数错误概率恰为 `x.toNat / 2^w`，其中 `x` 是重构后的无符号字。此概率只针对计数。

**Error bound**　The supplement already describes this approximation. With 8-bit shares `(1,0)` and mask `(255,0)`, skipping `η` changes the count from 0 to 1. The exact model keeps ideal comparison. The shortcut has unsigned count error probability `x.toNat / 2^w` for a uniform mask.

**Lean**　[`CrypTen.Wrap.skip_counterexample` · `skip_probability` · `reconstruct_nat` · `secure`](../MpcUC/CrypTen/Wrap.lean)

<a id="ct-03"></a>
### CT-03 · 相同明文的本地除法结果不同 / Share-dependent division

**明确理想功能**　在 8 位环上，`(1,1)` 和 `(2,0)` 均无回绕且都重构为 2。分别对份额除以 2 并向零取整后，前者重构为 0，后者为 1。只依赖明文的重构分布无法刻画这个例子。

**库中处理**　独立除法的理想功能按实际输入份额返回结果。带缩放的 64 位组合层在开始时允许模拟器得到观察方自己的原始内积份额。该接口已获证明，8 位反例没有排除其他 64 位组合接口。

**Specification**　Dividing the two nonwrapping splits of 2 towards zero gives 0 and 1. The standalone functionality uses the input shares. The scaled layer additionally allows the observer’s raw dot-product share at start. The 8-bit counterexample does not settle all possible 64-bit interfaces.

**Lean**　[`CrypTen.Rescale.share_dependence` · `no_plain_certificate` · `secure`](../MpcUC/CrypTen/Rescale.lean) · [`PortUC.Bridge.Staged.Sequential.boundary_certified`](../MpcUC/Boundary.lean) · [`CrypTen.Layer.Scaled.secure`](../MpcUC/CrypTen/Layer.lean)

<a id="ct-04"></a>
### CT-04 · 有符号回绕可能翻转商的符号 / Signed wrap can flip the quotient

**保留算法并量化误差**　两个 64 位份额均为 `2^63 − 65536`，重构为 `−131072`。明文除以 `65536` 得 `−2`，逐份额相除后重构为 `281474976710654`。两份余数均为 0，后续 ReLU 仍会选错分支。

**库中处理**　保留逐份额向零取整。没有有符号回绕时，误差严格小于两个输出整数单位。若精确整数内积 `S` 可用有符号 64 位表示，原始结果均匀分享，除数 `d` 为可表示的公开正整数，则回绕概率恰为 `|S+1| / 2^64`。对最终输出 `Y`，事件 `|Y − max(0,S/d)| ≥ 2` 的概率至多为此值。本地版本仍可能回绕。

**新增变体**　[`ViaBinary.wrap_example`](../MpcUC/CrypTen/ViaBinary.lean) 在同一对份额上给出 `−2`。[`Layer.Floor.decoded`](../MpcUC/CrypTen/FixedProduct.lean) 通过 A2B、XOR 份额算术右移和整字 B2A 组合实现除以 2 的幂后向下取整。以 `2^s` 为缩放因子且精确内积可表示时，解码后的误差严格小于 `2^(−s)`，无需向模拟器额外提供原始内积份额。

**Error bound**　Even exact local divisions can flip the sign after signed wrap. For a uniformly shared signed 64-bit dot product `S` and a representable positive divisor, `|S+1| / 2^64` is the exact wrap probability and an upper bound on the probability of a ReLU error of at least two integer units. Local division still permits wrap. The separate conversion-based variant gives −2 on this split. It uses a power-of-two divisor, floors negative quotients and keeps the intermediate share out of the ideal disclosure.

**Lean**　[`CrypTen.Rescale.wrap_sign_flip` · `error_lt_two`](../MpcUC/CrypTen/Rescale.lean) · [`CrypTen.SignedWrap.probability`](../MpcUC/CrypTen/SignedWrap.lean) · [`CrypTen.Layer.Scaled.distribution` · `error_probability`](../MpcUC/CrypTen/Accuracy.lean)

<a id="ct-05"></a>
### CT-05 · Beaver 三元组交付过早 / Early triple delivery

**调整披露时序**　提前交付本方三元组份额和待发送的掩码差值，不改变最终输出分布。但当参与方 1 的两个本地掩码均为偶数时，它已经能确定自身输出份额的最低位。要求该位到结束时才可知的模拟证书无法成立。

**库中处理**　标准模型在结束时原子交付本方三元组份额、掩码打开记录与本方输出。提前交付版本仍保留为反例。若需要预先交付，必须重新论证相应的接口。

**Timing**　The output law is unchanged, yet party 1 can predict a local output bit early when its two masks are even. The certified service groups the local triple, opening records and output at finish. Earlier delivery needs a compatible interface.

**Lean**　[`CrypTen.Beaver.early_same` · `Timing.early_rejected`](../MpcUC/CrypTen/BeaverTiming.lean) · [`CrypTen.Beaver.secure`](../MpcUC/CrypTen/Beaver.lean)

<a id="ct-06"></a>
### CT-06 · 整字 B2A 的位号和权重必须对齐 / Bit numbering and B2A weights

**明确位号约定**　将[补充材料 A.1.3](https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=3)的第 `b` 位按从 1 开始编号、最低位为第 1 位，并直接赋权 `2^b` 时，8 位输入 1 会重构为 2。一般地，这种读法给出 `2x mod 2^w`。该反例针对上述下标解释。

**库中处理**　采用从 0 开始的位号 `i` 和权重 `2^i`。从 1 开始编号时等价权重为 `2^(b−1)`。每位使用独立的算法 2 调用，最低位的权重为 1，最终加法分享在全环均匀分布。

**Index convention**　Interpreting the least significant bit as position 1 and weighting it by 2 doubles the word modulo `2^w`. We use zero-based positions with weight `2^i`, one independent call per bit and a uniform output split.

**Lean**　[`CrypTen.WordB2A.off_by_one` · `doubled` · `reconstruct` · `secure`](../MpcUC/CrypTen/WordB2A.lean) · [`PortUC.Bridge.Staged.WordGate.weighted`](../MpcUC/Weighted.lean)

<a id="ct-07"></a>
### CT-07 · 双向减法的两个符号可能同时为 1 / Both subtraction signs can be set

**改写定宽选择条件**　取 `x=−2^63, y=0`。两个方向的 64 位模差都等于 `−2^63`。按[补充材料 A.1.4](https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=4)用符号位实现小于，再用算术组合计算等值和不等值，结果为 `−1` 和 `2`。Lean 证明了原等值和不等值公式精确失效的条件是模差等于最小负数。普通大小比较还需排除相应方向的有符号减法溢出。

**库中处理**　保留原公式的环上 UC 规格，单列全域变体。大小比较在两数异号时选择第一个数的符号，同号时选择差的符号。等值变体令 `r` 为模差的环上绝对值，用 `MSB(r−1)` 判等，`MSB(−r)` 判不等。两种变体均已证明全域正确和分阶段 UC 安全，代价是额外的私有门调用。

**Fixed-width selector change**　At a modular difference of `−2^63` the two signs are both 1, so the arithmetic formulas give −1 and 2. We keep the original ring contract and provide full-range variants using sign selection for order and a ring magnitude test for equality.

**Lean**　[`CrypTen.Relations.pair_failure` · `signed_iff` · `overflow_example`](../MpcUC/CrypTen/Relations.lean) · [`CrypTen.TotalOrder.lt_correct` · `overflow_example` · `secure`](../MpcUC/CrypTen/TotalOrder.lean) · [`CrypTen.TotalEquality.agreement_iff` · `antipodal_example` · `secure`](../MpcUC/CrypTen/TotalEquality.lean)

<a id="ct-08"></a>
### CT-08 · 符号函数输出份额的奇偶性固定 / Fixed parity in sign shares

**明确理想功能**　按 `2[x>0]−1` 计算时，`sign(0)=−1`。若在本地将比较份额加倍，由 0 号方减 1，则第一份恒奇、第二份恒偶。即使比较份额均匀，最终份额也不满足全环均匀分享规格。按 `0−x` 判断正数还会遇到 [CT-01](#ct-01)。

**库中处理**　普通版保留实际分布，模拟器用一枚独立公平硬币补回加倍丢失的高位。若调用者需要均匀刷新，`Sign.Refreshed` 每次额外使用一份独立的理想 `−1` 分享。`Sign.total` 先做全域 ReLU，再严格判断正数，修正最小负数端点。两种输出规格都可选择全域判定。

**Specification**　Local doubling and a single subtraction of 1 force odd and even shares. The base simulator samples the missing high bit. A separate refreshed variant consumes an independent ideal split of −1. A ReLU-based test handles the signed minimum with either output law.

**Lean**　[`CrypTen.Sign.endpoints` · `parity` · `conditional` · `fresh_rejected` · `total_signed` · `Refreshed.secure`](../MpcUC/CrypTen/Sign.lean)

<a id="ct-09"></a>
### CT-09 · 重复写入要求双方采用相同规则 / Scatter needs a common winner

**明确理想功能**　两个源位置同时写入同一目标。若 8 位源份额对依次为 `(1,255)` 和 `(0,0)`，两个明文都是 0。若第一方取首项、第二方取末项，重构却得到 1。正字长下，双方选同一来源是对所有零分享都正确的充要条件。

**库中处理**　覆盖版约定公开全序下的最后一次写入生效，累加版把所有更新加到目标上。无写入的目标保留原份额。这是本库为冲突指定的语义，前提是索引映射公开。

**Specification**　Choosing different sources can reconstruct 1 from two zeros. Overwrite uses a common public last-writer rule and scatter-add sums all updates. The map and order are public model parameters.

**Lean**　[`CrypTen.Scatter.winner_agreement` · `last_writer` · `untouched` · `add_correct` · `secure`](../MpcUC/CrypTen/Scatter.lean)

<a id="ct-10"></a>
### CT-10 · 定点连乘的结合顺序影响结果 / Fixed-point products depend on association

**固定计算顺序**　设每次乘法后除以 2 并向下取整，记这一步为 `⊗`。在编码输入 `1,1,4` 上，`(1⊗1)⊗4 = 0`，而 `1⊗(1⊗4) = 1`。即使中间乘积没有溢出，重新分组也会改变结果。

**库中处理**　把公开索引顺序和逐步向下取整写入左折叠规格。原始环乘法另有普通乘积定理。定点版本已证明执行指定的逐步舍入运算，实数乘积的累计误差界仍待证明。

**Evaluation order**　With floor division by 2 after each multiplication, the two associations of encoded factors 1, 1 and 4 give 0 and 1. The fixed-point contract specifies a public left fold. A cumulative real-product error bound remains open.

**Lean**　[`CrypTen.Product.order_witness` · `raw_honest` · `fixed_honest` · `fixed_secure`](../MpcUC/CrypTen/Product.lean)

<a id="seaf"></a>
## SEAF

[论文算法 2 / Algorithm 2](https://www.usenix.org/system/files/usenixsecurity25-guo-hao-seaf.pdf#page=9) · [算法 6–7 与端点讨论 / Algorithms 6–7](https://www.usenix.org/system/files/usenixsecurity25-guo-hao-seaf.pdf#page=12) · [证明范围 / Scope](PROOFS.md#seaf)

<a id="seaf-01"></a>
### SEAF-01 · 算法 6 的分支基准项 / Algorithm 6 selector base

**修正公式**　令 `L,R` 为左右线性分支，`z` 为中段值，`m` 选中段，`b` 选右段。按第 5、9–11 行直译得 `R + m(z−R) + b(R−L)`。ELU 在 `x=0` 时，`L=−1, R=0, m=0, b=1`，无论 `z` 取何值都得到 1，期望为 0。

**库中处理**　按式 (4) 将第 9 行差值改为 `z−L`，第 11 行基准项改为 `L`。结果为 `L + m(z−L) + b(R−L)`。已证标志位互斥时等价于嵌套选择，并证明三区间的结果。

**Formula correction**　The literal selector returns 1 at the ELU origin for every table value. Following Eq. (4), the model uses `z−L` on line 9 and `L` as the base on line 11. The corrected expression agrees with nested selection for disjoint flags.

**Lean**　[`Study.SEAF.Selectors.alg6_printed_counterexample` · `alg6_nested` · `alg6_correct`](../MpcUC/SeafSelectors.lean)

<a id="seaf-02"></a>
### SEAF-02 · 算法 7 的负端点与查表误差 / Algorithm 7 endpoint folding

**保留算法并量化误差**　论文已指出 `x=−2^h` 时普通绝对值超出查表区间。取 `h=14`、64 个表项，输入 `−16384` 经普通折叠再降位会取索引 0，经调整后取 63。调整也可能把目标移到相邻网格点。一个合成阶跃函数即使网格拟合误差和截断扰动均为 0，端点误差仍可达 7。

**库中处理**　沿用论文的 `mABS`，负侧取 `−x−1`，同时保留普通折叠作对照。调整路径的误差界加入相邻点变化上界 `jump`，并要求奇偶性、外侧误差和有符号范围条件。7 是合成反例的数值。

**Error bound**　At `−16384` ordinary folding selects row 0 instead of 63. The model uses the paper’s adjusted fold `−x−1` on negative inputs and accounts for adjacent-point variation. The error of 7 belongs to a synthetic step function.

**Lean**　[`Study.SEAF.Selectors.alg7_endpoint` · `alg7_gelu_index` · `alg7_fold_range`](../MpcUC/SeafSelectors.lean) · [`Study.SEAF.EndToEnd.endpoint_jump`](../MpcUC/SeafEndToEnd.lean) · [`Study.SEAF.Combined.fitted7_error`](../MpcUC/SeafCombined.lean)

<a id="seaf-03"></a>
### SEAF-03 · 算法 2 的两个输出何时可知 / Algorithm 2 disclosure order

**调整披露时序**　在已建模的比较与等值判断之后，观察方可以确定自己的 DReLU 份额。若理想功能把两个输出份额都延迟至结束，测试中真实预测成功率为 1，理想预测成功率为 `1/2`。

**库中处理**　在开始阶段提供本方输入及 DReLU 份额，结束阶段再提供本方的负一判断份额。证明适用于该分阶段接口。

**Timing**　After comparison the local DReLU share is predictable with probability 1, versus `1/2` if both shares are delayed. The staged interface discloses that local share first and the local share of the test for equality to −1 at finish.

**Lean**　[`Study.SEAF.Timing.cannot_delay_both`](../MpcUC/TimingTest.lean) · [`Study.SEAF.staged`](../MpcUC/Timed.lean)

<a id="geo"></a>
## GEO

[算法 1 / Alg. 1](https://www.usenix.org/system/files/usenixsecurity26-guo-hao.pdf#page=9) · [算法 2 / Alg. 2](https://www.usenix.org/system/files/usenixsecurity26-guo-hao.pdf#page=10) · [算法 4 / Alg. 4](https://www.usenix.org/system/files/usenixsecurity26-guo-hao.pdf#page=12) · [算法 5 / Alg. 5](https://www.usenix.org/system/files/usenixsecurity26-guo-hao.pdf#page=13) · [算法 6 / Alg. 6](https://www.usenix.org/system/files/usenixsecurity26-guo-hao.pdf#page=20) · [证明范围 / Scope](PROOFS.md#geo)

<a id="geo-01"></a>
### GEO-01 · 算法 1 全宽比较中的越界常数 / Algorithm 1 full-width comparison

**修正位宽或编码**　令 `u=(a−B) mod L`、`v=b`。第 5–6 行计算 `¬(u < L−v)`。取 `L=16, B=8, a=b=0`，整数比较 `8<16` 为真，但把 16 存入 4 位字得到 0，比较结果反转。

**库中处理**　用等价条件 `L−1−u < v`，让两个操作数都严格小于 `L`。这里修正的是定宽表示，整数上的等价关系仍成立。

**Encoding change**　The comparison operand 16 becomes 0 in four bits. The equivalent predicate `L−1−u < v` avoids representing the modulus itself.

**Lean**　[`Study.GEO.Compare.sentinel_witness` · `full_equiv` · `words_correct`](../MpcUC/GeoCompare.lean)

<a id="geo-02"></a>
### GEO-02 · 算法 1 的压缩商位宽不足 / Algorithm 1 quotient width

**修正位宽或编码**　压缩分支令 `K=⌊L/(L−2B)⌋`。当 `K` 为 2 的幂且商可以取到 `K` 时，`⌈log₂ K⌉` 位装不下该值。取 `L=16, B=6, a=6, b=5`，两个商为 4 和 1。截成 2 位后，`4<1` 变成 `0<1`。

**库中处理**　用 `⌊log₂ K⌋+1` 位容纳含上端点的商。在该例中使用 3 位。Lean 同时检查操作数可表示性和算法的 MW 结果。

**Encoding change**　The inclusive upper bound `K=4` needs three bits. Two bits change the comparison of 4 and 1 into a comparison of 0 and 1. The model uses `⌊log₂ K⌋+1` bits and proves operand fit and MW correctness.

**Lean**　[`Study.GEO.Compare.width_witness` · `inputs_fit` · `algorithm1_correct`](../MpcUC/GeoCompare.lean)

<a id="geo-03"></a>
### GEO-03 · 算法 1–2 的 MW 取决于份额 / Algorithms 1–2 depend on the split

**明确理想功能**　模 16 时，`(0,0)` 和 `(1,15)` 重构为同一个 0，MW 分别为 0 和 1。若规格只接收明文，就不能唯一确定这个输出。

**库中处理**　把有序份额作为输入。算法 2 在 `4B ∣ L` 等前提下计算各自模 `2B` 后的份额的 MW，不承诺与原宽度的 MW 一致。

**Specification**　Two splits of zero have different MW values. The specification keeps both ordered shares. Under the divisibility and range hypotheses, Algorithm 2 targets the shares reduced modulo `2B`.

**Lean**　[`Study.GEO.same_plaintext`](../MpcUC/GeoCheck.lean) · [`Study.GEO.Lift.algorithm2_correct`](../MpcUC/GeoLift.lean)

<a id="geo-04"></a>
### GEO-04 · 算法 2 的双 OT 门可以提前返回 / Algorithm 2 sender timing

**仍待证明**　独立调度双 OT 门时，发送方提交后立即轮询即可取到结果。若理想功能等待双方提交，环境只凭结果是否已经就绪就能以优势 1 区分，双方均诚实时也成立。

**库中处理**　保留等待型规格的反例。现有对应证明限定为指定的七步诚实调用序列及所选视图。任意调度下还需要兼容的交付接口与新的实现证明。

**Open**　The raw two-OT sender can poll immediately. Output availability alone distinguishes a waiting service with advantage 1. The existing alignment covers a specific seven-command honest schedule. General scheduling remains open.

**Lean**　[`Study.GEO.Lift.Upstream.RawGate.timing_advantage` · `not_realizes_waiting`](../MpcUC/Upstream/RawGate.lean) · [`Study.GEO.Lift.Upstream.Comparison.certified_alignment` · `sender_timing`](../MpcUC/Upstream/Comparison.lean)

<a id="geo-05"></a>
### GEO-05 · 算法 5 的严格截断点 / Algorithm 5 cutoff at 8

**修正公式**　设 `X` 是含 `f` 位小数的非负编码，`DReLU(t)=[t≥0]`。第 4 行的 `8·2^f−X` 在 `f=2, ℓ=7, X=32` 时仍选中保留分支，尽管此时 `x=8`。在 `ℓ=6` 时若执行该门，常数回绕还会让 `X=0` 被拒绝。论文说明最小字长可省略该门。

**库中处理**　将测试量改为 `8·2^f−1−X`。在 `ℓ≥f+4`、`X≥0` 下已证它恰好实现 `x<8`。最小字长下所有允许输入都小于 8。

**Formula correction**　The nonnegative test includes the excluded endpoint `x=8`. The model subtracts one encoded unit before testing. This realizes the strict cutoff and agrees with omitting the gate at the minimum width.

**Lean**　[`Study.GEO.RangeExp.printed_boundary` · `cutoff` · `minimum_width`](../MpcUC/GeoRangeArithmetic.lean)

<a id="geo-06"></a>
### GEO-06 · 算法 5 的公开系数乘法需要恢复缩放 / Algorithm 5 fixed-point rescaling

**明确理想功能**　第 3 行的定点乘积需要恢复原精度。若把这一步理解成各方独立向下取整，`⌊1/2⌋+⌊1/2⌋=0`，而 `⌊(1+1)/2⌋=1`。

**库中处理**　模型先做本地整数乘法，再用理想操作校正有符号回绕、对合并乘积向下取整并重新分享。具体的安全截断协议仍需独立证明。

**Specification**　Local flooring can lose a unit. The model uses an explicit ideal operation for signed wrap correction, joint floor rescaling and resharing. A concrete truncation protocol remains to be proved.

**Lean**　[`Study.GEO.RangeExp.local_floor_witness` · `round_exact` · `correct_tape`](../MpcUC/GeoRangeExp.lean)

<a id="geo-07"></a>
### GEO-07 · 算法 5 置零分支的误差上界 / Algorithm 5 tail error

**保留算法并量化误差**　按 `f=12`、`1 ULP = 2^−12`、参考值为实数 `exp(−x)` 计算。在 `ℓ=17, x=8` 时，按严格截断规则返回 0，误差为 `4096·exp(−8)`，严格介于 1.37 和 1.375 ULP 之间。该度量下不能使用严格小于 1.37 的界。

**库中处理**　保留 `x≥8` 置零的做法，证明该分支在 `f=12` 时误差严格小于 1.375 ULP。若先把参考值舍入至小数点后六位，端点误差为 1.37216 ULP。这些数值不涵盖保留分支的查表误差。

**Error bound**　For 12 fractional bits the zero branch exceeds 1.37 ULP at `x=8`. The verified bound is below 1.375 ULP throughout that branch. Rounding the reference to six decimals gives 1.37216 ULP at the endpoint.

**Lean**　[`Study.GEO.Analytic.endpoint_tapes` · `discarded_ulp`](../MpcUC/Upstream/Real.lean) · [`Study.GEO.Analytic.endpoint_micro_ulp`](../MpcUC/Upstream/Error.lean)

<a id="geo-08"></a>
### GEO-08 · 算法 4 和 6 的本地右移可能回绕 / Algorithms 4 and 6 local shifts

**限制适用范围**　3 位份额 1 和 3 重构为 `−4`。右移一位的数学结果为 `−2`，各自右移再用 2 位有符号数重构却得到 `+1`。环上少一个进位，解码后绝对误差为 3。

**库中处理**　精确截断与本地移位分开证明。对本地移位，只有向下取整的值及其减一后的值都在目标有符号范围内，才使用误差至多一个单位的结论。

**Domain restriction**　Three-bit shares 1 and 3 encode `−4`. After local shifts the two-bit result is `+1` instead of `−2`. The one-unit signed bound requires room for the floor and its lower neighbour.

**Lean**　[`Study.GEO.Shift.signed_wrap_witness` · `exact_mod` · `signed_bound`](../MpcUC/GeoShift.lean)

<a id="geo-09"></a>
### GEO-09 · 算法 4 和 6 的本地行记录与输出相关 / Algorithms 4 and 6 correlated views

**明确理想功能**　固定输入并使用独立新鲜掩码时，要求模拟器运行时只凭本方输出份额，同时保留本方行掩码和双方输出的联合分布。满足定理所列零点表值的指数和正弦例子均否定了这一要求。

**库中处理**　本地移位版本启动时允许得到本方输入和三行本方份额的低位，每行分别为 `52−d` 或 `58−d` 位，结束时得到本方输出。已证明这些信息足够，尚未证明最小性。精确截断版本有单独的证书。

**Specification**　For the stated zero encodings an output share alone cannot simulate the required joint law. The local-shift model allows the local input and three low words at start, then the local output at finish. The disclosure is sufficient. Its minimality remains open.

**Lean**　[`Study.GEO.ShiftPrivacy.exp_zero` · `sin_zero`](../MpcUC/Upstream/ShiftPrivacy.lean) · [`Study.GEO.ShiftLeak.alg4_accepted` · `alg6_accepted`](../MpcUC/Upstream/ShiftLeak.lean)

<a id="reproduce"></a>
## 复现与维护 · Reproduction and maintenance

在仓库根目录运行 [`./verify.sh`](../verify.sh) 构建全部模块并执行公理审计。下面的 Lean 片段可以单独验证三个反例。各条目所链接的定理给出完整前提。

Run [`./verify.sh`](../verify.sh) from the repository root for the full build and axiom audit. The following examples replay three witnesses. The linked declarations above give their complete hypotheses.

```lean
import MpcUC

-- CT-01
example : CrypTen.Logic.gt (BitVec.intMin 64) 0 = true ∧
    CrypTen.Logic.relu (BitVec.intMin 64) = 0 := by decide +kernel

-- SEAF-01
example (z : Int) :
    Study.SEAF.Selectors.printed6 (-1) z 0 true false = 1 ∧
    Study.SEAF.Selectors.select6 (-1) z 0 true false = 0 :=
  Study.SEAF.Selectors.alg6_printed_counterexample z

-- GEO-02
example : Study.GEO.Compare.width 16 4 = 3 ∧
    (BitVec.ofNat 2 4 < BitVec.ofNat 2 1) ∧ ¬ (4 < (1 : Nat)) := by decide +kernel
```

新增条目时沿用项目编号，写明原始出处或建模假设、触发输入、预期与实际结果、库中的处理、剩余前提和 Lean 声明。若后续有更强的证明，保留原反例并说明新结论如何避开它。

Keep IDs stable. Record the source or assumption, witness, expected and observed results, model change, remaining conditions and Lean declarations. Keep the original witness when a stronger proof becomes available.
