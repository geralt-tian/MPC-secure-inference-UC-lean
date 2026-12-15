# Proof index · 证明索引

[English overview](../README.md) · [中文概览](../README.zh-CN.md) · [GMW UC](#gmw) · [SEAF](#seaf) · [GEO](#geo) · [Composition · 组合](#composition) · [Regression tests · 回归测试](#regressions)

Run `#check` after `import MpcUC`. The SEAF and GEO sections omit the prefixes `Study.SEAF.` and `Study.GEO.` respectively. The links open the corresponding definitions and proofs.

在 `import MpcUC` 后用 `#check` 查看定理的完整前提。下文两节分别省略命名空间前缀 `Study.SEAF.` 和 `Study.GEO.`。例如

```lean
import MpcUC

#check Study.SEAF.Circuit.alg7
#check Study.SEAF.Circuit.fitted7_error
#check Study.GEO.Lift.Upstream.replace_ot_sfe
#check Study.Papers.extend
```

**Reading the claims · 如何解读结论**

- [`PortUC.Certified`](../MpcUC/Operator.lean) gives reconstruction on every tape and perfect [two-stage emulation](../MpcUC/Execution.lean) for either fixed passive observer. A caller can submit both shares and receive both outputs. The simulator sees only the specified disclosures at each stage.<br>
  本地证书保证每条随机分支都满足后置条件，并对任一固定的半诚实观察方证明两阶段完美模拟。调用者可以提交双方份额、接收双方输出。模拟器只能按规定时序获取允许披露的信息。
- [`PortUC.Interactive`](../MpcUC/Interactive.lean) permits interleaving at individual ideal calls. Both local models use finite paths. [Frontier UC](../MpcUC/Upstream/UC.lean) has a separate machine model. The theorems below do not convert a local certificate or a joint distribution equality into Frontier `UC.Realizes`.<br>
  本地交互模型允许在理想调用之间交错执行。两个本地模型的执行路径都有限。Frontier UC 使用独立的机器模型，当前没有从本地证书或联合分布等式推导 Frontier `UC.Realizes` 的定理。

<a id="gmw"></a>
## Frontier UC · GMW reference implementations / GMW 参考实现

[`Study.Upstream.GMW.Secure`](../MpcUC/Upstream/GMW.lean) proves that one Boolean circuit computes both masked maps and that its passive GMW protocol satisfies Frontier `UC.Realizes` for `fsfe (masked ref)`. [Circuit synthesis](../MpcUC/Upstream/Synthesis.lean) is by truth table and may require exponentially many gates. This establishes existence for each fixed width. The specialized protocols in the papers have separate trace-level claims below.

每个固定位宽下，都存在一个布尔电路同时计算实现和参考定义的掩码函数，并通过 Frontier 的被动 GMW 协议实现对应理想功能。真值表综合可能产生指数数量的门。论文专用协议的执行轨迹另行分析。

| Lean declarations · 定理入口 | Exact scope · 适用范围 |
|---|---|
| [`Study.SEAF.Circuit.alg1`, `alg2`, `alg3`, `alg4`](../MpcUC/Upstream/SeafGMW.lean) | The flags are packed most-significant first. 掩码在整个输出字上按模加法施加。多个标志位重构后按高位到低位读取，份额格式区别于逐位异或。 |
| [`Study.SEAF.Circuit.alg5`, `alg6`, `alg7`](../MpcUC/Upstream/SeafGMW.lean) | Fixed public rounding. Each party packs its own branch shares using `pack6` or `pack7`. 公开舍入位与折叠开关分别设置。[`Circuit.fitted6_error`, `Circuit.fitted7_error`](../MpcUC/Upstream/SeafGMW.lean) 将下方误差界转移到任意两个掩码下重构的电路输出。 |
| [`Study.GEO.Circuit.alg1`, `alg2`, `alg3`, `alg5`](../MpcUC/Upstream/GeoGMW.lean) | Total functions check their domain and return zero off domain. 定宽电路内检查输入约束，越界时输出零。[`Circuit.signed_boundary`](../MpcUC/Upstream/GeoGMW.lean) 覆盖前三个算法的正负边界。 |
| [`Study.GEO.Circuit.alg4`, `alg5_table`, `alg6`](../MpcUC/Upstream/GeoGMW.lean) | Exact-floor exp and sine tables. `alg5_table` links the exp table to range reduction. 精确截断版本包含指数、正弦及将指数表用于范围缩减的实例。 |
| [`Study.GEO.Circuit.alg4_shift`, `alg6_shift`](../MpcUC/Upstream/GeoGMW.lean) | Fixed per-row tapes, with low-bit carries in the reference. 行掩码是固定数值参数。证书只覆盖保留进位项的电路函数，不涵盖原始本地移位协议的随机轨迹。 |

[`Study.Upstream.GMW.shares`, `reconstruct`, `fresh`](../MpcUC/Upstream/GMW.lean) give shares `(r+s, f(q)−(r+s))`. The parties supply `r,s` privately. One fresh, independent uniform contribution suffices for a uniform split. [`Secure.compose`](../MpcUC/Upstream/GMW.lean) permits substitution in a call-bounded outer protocol with an existing realization proof. The [upstream GMW model](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/Concrete.lean#L31-L43) fixes passive ideal OT internally.

双方以私有输入方式提供掩码贡献。固定一方的贡献，另一方独立均匀采样即可得到均匀加法分享。若外层协议已有理想子调用的实现证明且满足调用次数限制，可以替换整个算子。上游 GMW 固定使用被动理想 OT，非空腐化集合下不能直接用 `composeMulti` 替换其内部 OT。

<a id="seaf"></a>
## SEAF

[Guo et al., USENIX Security 2025](https://www.usenix.org/conference/usenixsecurity25/presentation/guo-hao-seaf) · [Algorithms 1–7, PDF pp. 8–12](https://www.usenix.org/system/files/usenixsecurity25-guo-hao-seaf.pdf#page=8)

### 1–4 · Interval tests and flags / 区间判断与标志位

For 1, 3 and 4, `x` is the signed integer encoding in a `k+h+1` bit word. Exact truncate-and-reduce (TR) computes `⌊x / 2^h⌋` with `k+1` bits.<br>
算法 1、3、4 中的边界均以编码整数计。精确截断降位保留符号位，负数向下取整。

| Algorithm · 算法 | Arithmetic · 算术定理 | Simulation and scope · 模拟与范围 |
|---|---|---|
| 1 · InSingle | [`Intervals.alg1_correct`](../MpcUC/SeafIntervals.lean) | [`Intervals.alg1_accepted`](../MpcUC/SeafIntervalPorts.lean) · Ideal TR and Zero. The public window `[α, α+2^h)` fits the signed domain. 公开半开区间不得越过有符号边界，证明涵盖平移时的回绕。 |
| 2 · DReLU & negone | [`flags_correct`, `reconstruct`](../MpcUC/SeafCheck.lean) · `x ≥ 0`, `x = −1` | [`OT.accepted`](../MpcUC/Registry.lean) · Ideal Comp&Eq and [two opposite 1-out-of-2 OTs](../MpcUC/SeafOT.lean). 本方 DReLU 份额先披露，负一判断份额在交付时披露。 |
| 3 · InCate2 | [`Intervals.alg3_correct`](../MpcUC/SeafIntervals.lean) · `x ≥ 0`, `−2^h ≤ x < 0` | [`Intervals.alg3_expanded_accepted`](../MpcUC/SeafIntervalChains.lean) · TR followed by Algorithm 2 with ideal Comp&Eq and shared AND. 展开算法 2，保留理想比较、等值判断和共享与门。 |
| 4 · InCate3 | [`Intervals.alg4_correct`](../MpcUC/SeafIntervals.lean) · adds `0 ≤ x < 2^h` | [`Intervals.alg4_expanded_accepted`](../MpcUC/SeafIntervalChains.lean) · Zero uses the same TR shares as Algorithm 2. 额外的判零调用和算法 2 共用同一对截断份额。 |

**Frontier MPC variant of Algorithm 2 · 算法 2 的另一种实现**<br>
[`Upstream.privacy`](../MpcUC/Upstream/Mpc.lean) uses Frontier shared multiplication in its ideal 1-out-of-4 OT world. [`Upstream.seaf_joint`](../MpcUC/Upstream/Composition.lean) proves exact equality of the joint law of both outputs, one party's comparison view and its Frontier OT view.<br>
此实现使用理想四选一 OT。联合分布证明同时保留双方输出、一方的比较视图和该方在 Frontier 中的 OT 视图。上表的双向二选一 OT 实现另有独立证明。

### 5 · Dynamic precision and affine evaluation / 动态精度与仿射求值

- [`Precision.row_minimax`, `Precision.grid_minimax`, `Precision.chosen_optimal`](../MpcUC/SeafPrecision.lean) minimize integer-grid error over the allowed coefficients, then Eq. (8) cost over feasible candidates in the supplied list. The fit includes floor division.<br>
  在合法系数范围内最小化编码网格上的最大误差，再从给定的可行精度候选中选取式 (8) 代价最低的一组。目标是整数参考函数，拟合已计入向下取整。
- [`Affine.algorithm5`, `Affine.accepted`, `Affine.fitted_error`](../MpcUC/SeafAffine.lean) cover index reduction, signed product, intercept extension and modular addition with independently masked ideal replies. The caller specifies a distribution on rounding increments `{0,1}`. A successful fit yields at most `ε+1` output units on the grid when the error interval fits.<br>
  证明涵盖索引降位、有符号乘积、截距符号扩展和模加法。理想回复独立掩码，调用者明确指定近似截断的舍入分布。选参成功、输入在网格内且结果区间可表示时，误差至多为 `ε+1` 个输出单位。

### 6–7 · Activation evaluation / 激活函数求值

[`Combined.accepted6`, `Combined.accepted7`, `Combined.eval6`, `Combined.eval7`](../MpcUC/SeafCombined.lean) compose Algorithm 3 or 4 with Algorithm 5 and ideal secure selectors in one activation. Both use a **fixed public rounding bit**. The caller supplies shares of the outer linear branches.<br>
组合证书连接区间判断、仿射求值和理想安全选择。舍入位公开且固定，外侧线性分支由调用者提供份额。内部子调用无法单独调度。

| Algorithm · 算法 | Selector and correction · 选择与修正 | Encoded error bound · 编码误差上界 |
|---|---|---|
| 6 · Category 2 | [`Selectors.alg6_correct`, `Selectors.alg6_nested`](../MpcUC/SeafSelectors.lean) · Use the left base from Eq. (4). 式 (4) 以左分支为基准，等价于嵌套选择。 | [`Combined.fitted6_error`](../MpcUC/SeafCombined.lean) · `max(ε+1, el, er)` given separate left and right bounds and signed fit. 需分别给出两侧误差界并排除有符号溢出。 |
| 7 · Category 3 | [`Selectors.alg7_correct`, `Selectors.alg7_endpoint`](../MpcUC/SeafSelectors.lean) · At `x = −2^h`, the adjusted fold `−x−1` stays on the grid. 普通绝对值在负端点超出网格，未调整路径另需[端点假设](../MpcUC/SeafEndToEnd.lean)。 | [`Combined.fitted7_error`](../MpcUC/SeafCombined.lean) · `max(tail, ε+1+jump)` for adjusted folding under parity, adjacent-point, tail and signed-fit hypotheses. 调整路径需给出奇偶性、相邻点变化、外侧误差及可表示范围。 |

<a id="geo"></a>
## GEO

[Guo et al., USENIX Security 2026](https://www.usenix.org/conference/usenixsecurity26/presentation/guo-hao) · [Algorithms 1–5, PDF pp. 9–13](https://www.usenix.org/system/files/usenixsecurity26-guo-hao.pdf#page=9) · [Algorithm 6, Appendix B](https://www.usenix.org/system/files/usenixsecurity26-guo-hao.pdf#page=20)

[`Request`](../MpcUC/GeoAdapter.lean) for Algorithms 1–3 uses ordered shares `a,b ∈ [0,L)`, `L = 2H`, `0 < B ≤ H` and signed sum `−B ≤ x < B`. [`theorem1`, `same_plaintext`](../MpcUC/GeoCheck.lean) explain why MW depends on the shares even when the plaintext is fixed.<br>
算法 1–3 的输入为有序份额。上述范围包含负端点，覆盖原文严格界内的输入。同一明文的不同分解可以有不同的 MW 值。

### 1–3 · MW and division / MW 与除法

| Algorithm · 算法 | Arithmetic · 算术定理 | Simulation and scope · 模拟与范围 |
|---|---|---|
| 1 · MW | [`Compare.algorithm1_correct`, `Compare.inputs_fit`](../MpcUC/GeoCompare.lean) · Full comparison uses `L−1−u < v`. Compressed comparison reserves `⌊log₂ K⌋+1` bits for `K = ⌊L/(L−2B)⌋`. | [`Algorithm1.accepted`, `Algorithm1.loop_correct`](../MpcUC/GeoAlgorithm1.lean) · Three branches with two-bit output shares, using ideal comparison and OT-based B2A or a loop of ideal OTs for small B. 全宽分支避开哨兵值 L，压缩分支能表示 K。比较与布尔转算术分支使用理想比较和 OT，当 `8B < 3L` 时循环中每项使用一次独立的理想 OT。 |
| 2 · MW conversion | [`Lift.lemma3`, `Lift.theorem2`, `Lift.algorithm2_correct`](../MpcUC/GeoLift.lean) · Requires `4B ∣ 2H`. | [`Lift.accepted`](../MpcUC/GeoLiftPort.lean) · Two ideal word OTs. 输出对应分别模 `2B` 后的低位份额，原宽度上的 MW 可能不同。 |
| 3 · Division | [`Division.division`, `Division.temp_exact`, `Division.width_iff`](../MpcUC/GeoDivArithmetic.lean) · [`Division.correct_tape`](../MpcUC/GeoDivCalls.lean) | [`Division.accepted`](../MpcUC/GeoDivision.lean) · Ideal MW, two LUTs, DReLU and B2A. Signed floor division for `H=2^w`, `0 < d ≤ 2^k`. 负数采用向下取整和欧几里得余数，进位判断使用 `k+1` 位。 |

**Frontier UC for Algorithm 2 · 算法 2 的上游组合证明**<br>
[`Lift.Upstream.replace_ot`, `Lift.Upstream.replace_ot_sfe`](../MpcUC/Upstream/UC.lean) give Frontier `UC.Emulates` after substituting both word OTs in one outer protocol. The concrete construction assumes two isolated ideal SFE instances. For this specialized two-OT protocol, a Frontier realization of ideal MW remains open. `Lift.Upstream.gate_bounded` bounds calls per activation by four. `Lift.Upstream.honest_correct` proves reconstruction for every trace supported by the specified honest, non-aborting schedule.<br>
组合证明允许替换两个字 OT 子程序，具体实例依赖两个隔离的理想 SFE。每次激活至多调用四次。正确性覆盖给定诚实、无中止调度的所有可能轨迹。该专用双 OT 协议对理想 MW 功能的 Frontier `UC.Realizes` 尚待证明。该文件的 `Lift.Upstream.receiver_and_sfe` 另证接收方获得明文输出的 AND。

### 4–6 · Exponentiation, range reduction and sine / 指数、范围缩减与正弦

[`Analytic.power`, `Analytic.sine`, `Analytic.sine_four_terms`](../MpcUC/Upstream/Real.lean) prove Eqs. (13) and (12) over ℝ, with a positive base for real powers. The encoded programs below take their table encodings as parameters. A worst-case error bound including table generation and all intermediate rounding remains open.<br>
实数恒等式与定点程序分别证明，幂函数要求底数为正。编码表由调用者提供，包含制表和全部中间舍入的端到端最坏误差界仍待证明。

| Algorithm · 算法 | Encoded execution · 编码执行 | Security boundary · 安全边界 |
|---|---|---|
| 4 · Exp | [`Tables.Exp.algorithm4`](../MpcUC/GeoTables.lean) · `f+3` input bits, output precision `d ≤ 52`, output width `l ≤ 2μ+2+d`. | [`Tables.Exp.exact`, `Tables.Exp.accepted`](../MpcUC/GeoTables.lean) · Ideal exact TR variant. 精确截断版本单独取得本地证书。 |
| 5 · Range exp | [`RangeExp.cutoff`, `RangeExp.reduced_exact`](../MpcUC/GeoRangeArithmetic.lean) · `X ≥ 0`, `l ≥ f+4`. DReLU tests `8·2^f−1−X` for a strict cutoff. | [`RangeExp.correct_tape`, `RangeExp.accepted`](../MpcUC/GeoRangeExp.lean) · Ideal encoded exp, floor rescaling, DReLU and MUX. 以减一实现严格边界，显式处理缩放与向下取整。[`Tables.Exp.algorithm5`](../MpcUC/GeoTables.lean) 连接精确截断版本的数值目标。 |
| 6 · Sin | [`Tables.Sin.algorithm6`](../MpcUC/GeoTables.lean) · 16-bit local factors, 32-bit corrections, 64-bit rows, `d ≤ 58`, `5+d ≤ l`. | [`Tables.Sin.exact`, `Tables.Sin.accepted`](../MpcUC/GeoTables.lean) · Ideal exact TR followed by lookup and sign extension. 证书涵盖精确截断、查表和符号扩展。 |

**Local shifts in 4 and 6 · 算法 4、6 的本地移位**<br>
[`Shift.algorithm4`, `Shift.algorithm6`, `Shift.signed_bound`](../MpcUC/GeoShift.lean) characterize the shifted sum as the floor minus the low-bit carry modulo the result width. The signed error theorem requires both the floor and its lower neighbour to fit. The exact-TR certificates do not apply to local shifts.<br>
两份额分别右移会丢失低位进位。只有当向下取整值及其下一较小整数都可表示时，才能推出有符号误差至多一个单位。上述精确截断证书不覆盖这种本地移位轨迹。

**From factors to final words · 从因子到定点输出**

[ExpFactors](../MpcUC/Upstream/ExpFactors.lean) proves exact signed products at fractional precisions 10 + 10 + 32. [SinFactors](../MpcUC/Upstream/SinFactors.lean) proves the grouped polynomial at 14 + 14 + 30, with `NoWrap` obligations for two 32-bit operations and the final 64-bit addition. Each budget *E* is a weighted sum of component errors in output ULP. [Room](../MpcUC/Upstream/Rounding.lean) requires the selected row's floor and its lower neighbour to fit in the signed destination.

幂函数的两个全宽乘法保持精确，正弦的六个乘法也保持精确。正弦还要求两次 32 位加减和最后一次 64 位加法不溢出。误差预算 *E* 由各因子的实际编码误差和幅值计算，要求选中行向下取整后的结果及其下一较小整数均可表示。

| [Reconstructed output](../MpcUC/Upstream/TableAccuracy.lean) · 重构结果 | Error in output ULP · 输出误差 |
|---|---|
| `Circuit.alg4_ulp`, `Circuit.alg6_ulp` | Exact floor gives error < *E* + 1. 精确截断增加的误差小于一个输出单位。 |
| `Circuit.alg4_shift_ulp`, `Circuit.alg6_shift_ulp` | Local shifts give error < *E* + 2 for every row mask. 逐份额移位可能多丢一个进位，界对任意行掩码都成立。 |
| `Circuit.alg5_table_ulp` | Use Algorithm 4's exact-floor table in Algorithm 5 at precision 12. 保留分支使用三个指数因子的误差和公共系数的误差，丢弃分支不要求表项可表示。 |

**Algorithm 5 error · 算法 5 的误差**<br>
[`Analytic.retained_shift_ulp`, `Analytic.discarded_ulp`, `Analytic.endpoint_tapes`](../MpcUC/Upstream/Real.lean) measure absolute error against exact `exp(−x)` in units of `2^(−f)`. Below 8 the shift alone costs less than one unit with exact exp and exact `exp(−4)`. For `f=12` and `x ≥ 8`, returning zero costs less than 1.375 units. At `x=8` with 17-bit words, the error exceeds 1.37 on every tape.<br>
按真实指数值计，保留分支的单独平移误差小于一个单位，假设指数及系数精确。当 `l=17, f=12, x=8` 时，修正后协议在每条随机分支上的误差都严格介于 1.37 和 1.375 之间，故在这一度量下不能采用严格小于 1.37 的界。

[`Analytic.endpoint_micro_ulp`, `Analytic.retained_total_ulp`, `Analytic.range_tapes_ulp`](../MpcUC/Upstream/Error.lean) separate reference precision from arithmetic errors. Rounding the reference to the nearest millionth gives endpoint error `1.37216` ULP. For the retained branch, write `c` for the decoded coefficient, `u` for the reduced input and `E₁,E₂` for upper bounds on the lookup and coefficient errors in output units. The error is strictly below `2 + abs(c)·E₁ + exp(u)·E₂`. The two units cover the argument shift and floor rescaling.

若将参考值四舍五入至小数点后六位，端点误差为 `1.37216` ULP。保留分支的界以查表和系数误差上界为前提，另计参数平移、缩放取整各一个单位。`range_tapes_ulp` 在精度 12 时覆盖两条分支的所有随机输出。

[`Circuit.alg5_post`, `Circuit.alg5_ulp`](../MpcUC/Upstream/GeoAccuracy.lean) transfer the Algorithm 5 postcondition and its conditional error bound to the masked circuit output for arbitrary mask contributions. 算法 5 的电路输出重构后也满足上述条件误差界，与双方提供的掩码取值无关。

<a id="composition"></a>
## Composition · 跨论文组合

| Entry point · 入口 | Claim · 结论 |
|---|---|
| [`Study.Papers.accepted`, `replace`, `extend`](../MpcUC/Papers.lean) | Route SEAF 2 with GEO 1. Add any certified port via [`PortUC.Certified.substitute`](../MpcUC/Context.lean). 同一固定观察方下可再接入任一有证书的端口，复用上下文替换定理。 |
| [`Study.Papers.messages`](../MpcUC/Papers.lean) | Interleave [SEAF 2](../MpcUC/SeafInteractive.lean) and [GEO 2](../MpcUC/GeoInteractive.lean) across session identifiers. 按理想调用粒度交错会话，OT 内部仍是原子操作。 |
| [`Study.Papers.posterior`, `downstream`](../MpcUC/Upstream.lean) | CSLib secrecy for the finite uniform mask generator and zero statistical distance after randomized processing of paired outputs. 对实际均匀掩码生成器证明后验隐私，组合输出经随机后处理仍具有零统计距离。 |

<a id="regressions"></a>
## Regression tests · 反例与回归测试

- [`PortUC.Rejection.fixedFalse_not_certified`, `leaky_not_certified`](../MpcUC/Rejection.lean) reject biased shares and a leaking transcript. 重构正确仍可能有份额偏差，输出分布相同仍可能泄露信息。
- [`Study.SEAF.Timing.cannot_delay_both`](../MpcUC/TimingTest.lean) and [`Study.GEO.Shift.Timing.cannot_delay_error`](../MpcUC/GeoShift.lean) distinguish overly delayed ideal disclosures. 推迟披露本方 DReLU 份额或忽略本地份额与进位的相关性，会被给定环境区分。
- [`Study.SEAF.Selectors.alg6_printed_counterexample`, `alg7_gelu_index`](../MpcUC/SeafSelectors.lean) and [`Study.SEAF.EndToEnd.endpoint_jump`](../MpcUC/SeafEndToEnd.lean) check branch selection and endpoint sensitivity. 算法 6 按印刷公式代入 ELU 在零点的分支值得到 1，式 (4) 得到 0。算法 7 的折叠可改变表索引，仍需控制目标值跳变。
- [`Study.GEO.Compare.sentinel_witness`, `width_witness`](../MpcUC/GeoCompare.lean), [`Study.GEO.RangeExp.printed_boundary`](../MpcUC/GeoRangeArithmetic.lean) and [`Study.GEO.Shift.signed_wrap_witness`](../MpcUC/GeoShift.lean) show concrete finite-word failures. 验证哨兵截断、商位宽不足、边界误判和有符号回绕。

[ReLU extension](../MpcUC/Examples/Relu.lean) · `Study.Examples.Relu.secure` and `result` cover all widths and both output masks. `unsigned_rejected` refutes the unsigned shortcut at 8 bits. 新增 ReLU 的例子涵盖安全性、重构与无符号错误反例。
