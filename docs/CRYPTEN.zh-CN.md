# CrypTen · 从秘密分享证明到单个 ReLU 神经元

[English](CRYPTEN.md) · [框架概览](../README.zh-CN.md) · [证明索引](PROOFS.md) · [问题与模型修改](FINDINGS.md#crypten) · [Lean 入口](../MpcUC/CrypTen.lean)

**已经证明了什么？** 两方分别持有输入向量和权重向量的加法份额。向量长度 `n` 任意，先做私有内积，再计算一个无偏置的 ReLU 输出，结果仍以份额交付。我们证明了三种连接方式各自的分阶段 UC 安全性和数值正确性。

模型依据 [Knott 等人的 NeurIPS 2021 论文][paper]和[补充材料][sup]，算子名来自[表 3][table]。本文限定为两方，选用 64 位前缀加法电路，并明确了各阶段的披露内容和舍入约定。结论限于这些算法模型，不涵盖软件版本与模型的一致性。

## 沿着计算图读证明

```mermaid
flowchart LR
    X["输入和权重份额"] --> D["私有内积"]
    D -->|无缩放| R["ReLU"]
    D --> L["逐份额向零取整"] --> R
    D --> A["A2B"] --> H["XOR 份额算术右移"] --> B["整字 B2A"] --> R
    R --> Y["新的输出份额"]
```

三条分支任选一条。ReLU 将输入转为 XOR 份额，提取符号位并用单比特 B2A 转回算术分享，最后让输入乘以 1 减符号位。每次私有门调用都使用新鲜且独立的理想预处理材料。

| [组合定理](../MpcUC/CrypTen/Layer.lean) | 理想功能交给模拟器的信息 | 诚实调度下的正确性 |
| --- | --- | --- |
| `Layer.secure n` | 开始时给本方的向量份额，结束时给本方的输出份额 | `Layer.honest` 给出环上语义。若满足 `Fits`，`Layer.signed` 保证结果精确等于整数内积的 ReLU。 |
| `Layer.Scaled.secure d n` | 开始时还给本方的原始内积份额 | `Layer.Scaled.honest` 描述可能的舍入结果。[`distribution` 和 `error_probability`](../MpcUC/CrypTen/Accuracy.lean) 给出输出分布及误差概率上界。 |
| [`Layer.Floor.secure s n`](../MpcUC/CrypTen/FixedProduct.lean) | 仅本方初始输入和最终输出份额 | `signed` 和 `decoded` 证明精确向下取整及解码误差界，要求 `Fits`。 |

记 `S` 为逐项重构成有符号整数后计算的精确内积。`Fits` 要求 $-2^{63} \le S < 2^{63}$。给定可表示的公开正除数 $d$，双方分别对自己的有符号原始份额做向零取整的除法。记**本地除法版本**最终重构的有符号整数为 $Y$，Lean 证明了

$$
\Pr\left[\left|Y-\max(0,S/d)\right|\ge 2\right]\le \frac{|S+1|}{2^{64}}.
$$

阈值是进一步解码前的两个输出整数单位。例如原始内积为 65535 时，上界为 $2^{-48}$。如果内积取有符号 64 位最大值，上界达到 $1/2$。这个概率只衡量数值误差，与 UC 安全性分开证明，也不含原始输入编码时的量化误差。

当 `(m, S − m)` 是均匀加法分享时，[有符号回绕概率](../MpcUC/CrypTen/SignedWrap.lean)恰好等于右侧的数值。式中的 `+1` 来自补码取值区间的不对称性。`safe_round` 证明在没有回绕的份额上绝对误差严格小于 2。发生回绕时，结果也可能仍满足误差要求。最终上界对真实协议的输出分布求平均，无需假定随机份额永不回绕。

### 通过分享转换精确向下取整

[`ViaBinary.floor`](../MpcUC/CrypTen/ViaBinary.lean) 先做 A2B，再对各自的 XOR 份额算术右移 `s` 位，最后做整字 B2A。对任意加法份额，重构结果都是原有符号整数除以 $2^s$ 后向下取整。比如 `−3` 除以 2 得 `−2`。这是库中新增的协议变体。它需要额外转换和预处理，与向零取整的接口不可直接互换。

若输入与权重按 $2^s$ 编码，精确整数内积 `S` 落在有符号 64 位范围内，则最终输出 `Y` 满足

$$
Y = \max(0,\lfloor S/2^s\rfloor),\qquad
\left|Y/2^s-\max(0,S/2^{2s})\right| < 2^{-s}.
$$

此界对每个诚实返回成立。它以已经编码的输入为基准，只在内积结束后缩放一次。逐步缩放的 `prod` 需固定运算顺序，见[结合顺序反例](FINDINGS.md#ct-10)。

## 算子拆解

**UC** 表示指定变体已有分阶段 UC 实现与重构结论。**通用模型**表示已经证明一类参数化算法，具体张量操作仍需给出对应的索引映射。下表的 Lean 名称省略 `CrypTen` 前缀。原始乘积指模 $2^w$ 的结果，尚未恢复定点缩放。

| 算子 | 算法与前提 | Lean 证据 |
| --- | --- | --- |
| [`add`, `sub`, `neg`, `mul`](../MpcUC/CrypTen/Arithmetic.lean) | UC · 64 位本地运算与公开整数倍乘。仅一方加公开偏置，输出沿用原份额的确定性变换。 | `Local.secure`, `affine_eq`, `add_eq`, `subtract_eq`, `neg_eq`, `scale_eq` |
| [`sum`, `cumsum`, `trace`](../MpcUC/CrypTen/Reduction.lean) | UC · 单轴求和、含当前位置的前缀和、方阵对角线和。各项共用缩放因子。 | `Reduction.sum_secure`, `Reduction.cumsum_honest`, `Reduction.trace_correct` |
| [`mul`](../MpcUC/CrypTen/Beaver.lean) | UC · 私有标量乘法。一次打开两个掩码差值，公开交叉项只加一次。 | `Beaver.reconstruct`, `Beaver.secure` |
| [`square`](../MpcUC/CrypTen/Square.lean) | UC · 使用随机数及其平方的一次性相关份额，打开一个掩码差值。 | `Square.reconstruct`, `Square.secure` |
| [`dot`, `matmul`](../MpcUC/CrypTen/Bilinear.lean) | UC · 两个操作数均保密，维度公开。一次双线性三元组覆盖完整结果，联合模拟各元素的相关性。 | `Bilinear.Map.joint`, `Bilinear.dot_secure`, `Bilinear.matmul_secure` |
| [`ger`](../MpcUC/CrypTen/Outer.lean) | UC · 两个私有向量的外积，输出完整矩阵。 | `Bilinear.ger_correct`, `Bilinear.ger_secure` |
| [`conv1d`, `conv2d`](../MpcUC/CrypTen/Convolution.lean) | UC · 私有卷积核，单通道互相关。仅取完整窗口，步长与膨胀率均为 1，无偏置。 | `Convolution.conv1d_secure`, `Convolution.conv2d_correct`, `Convolution.conv2d_secure` |
| [`xor`, `not`, `shift`, `mask`](../MpcUC/CrypTen/LocalBinary.lean) | UC · 任意位宽的 XOR、NOT、公开掩码 AND/OR/XOR、逻辑移位与算术右移。保留确定性本地份额。 | `LocalBinary.xor_secure`, `LocalBinary.honest`, `LocalBinary.secure`, `LocalBinary.no_refresh` |
| [`and`](../MpcUC/CrypTen/Binary.lean) | UC · 两个私有 XOR 分享字的打包 AND，使用独立二进制 Beaver 三元组。 | `Binary.reconstruct`, `Binary.secure` |
| [`A2B`](../MpcUC/CrypTen/SPKBeaver.lean) | UC · 64 位加法份额转 XOR 份额，六层前缀电路共调用 13 次打包私有 AND，保留本方各次记录。 | `SPKBeaver.count`, `SPKBeaver.gate_law`, `SPKBeaver.secure` |
| [`B2A`](../MpcUC/CrypTen/B2A.lean) | UC · 算法 2，用一个新鲜相关比特和一次掩码 XOR 打开，把单个比特转为算术分享。 | `B2A.reconstruct`, `B2A.secure` |
| [`B2A`](../MpcUC/CrypTen/WordB2A.lean) | UC · 任意位宽整字。每位使用独立的相关比特，从最低位权重 1 开始合并，输出新鲜加法分享。 | `WordB2A.reconstruct`, `WordB2A.honest`, `WordB2A.secure` |
| [`A2B→B2A`, `B2A→A2B`](../MpcUC/CrypTen/RoundTrip.lean) | UC · 64 位双向往返保值并刷新份额。固定输入份额后，观察方的中间份额与最终双方输出份额对独立。 | `RoundTrip.Additive.secure`, `RoundTrip.Xor.secure`, `RoundTrip.Additive.intermediate`, `RoundTrip.Xor.intermediate` |
| [`ltz`, `lt`](../MpcUC/CrypTen/Compare.lean) | UC · 提取符号位。用减法实现有符号小于时，差值须无有符号溢出。 | `LTZ.honest`, `Compare.signed`, `Compare.secure` |
| [`gt`, `ge`, `le`, `eq`, `ne`](../MpcUC/CrypTen/Relations.lean) | UC · 论文公式的环上语义。`signed_iff` 给出了结果恰好编码预期布尔值的充要条件。 | `Relations.secure`, `Relations.signed_iff`, `Relations.pair_failure` |
| [`lt`, `gt`, `ge`, `le`](../MpcUC/CrypTen/TotalOrder.lean) | UC · 全域有符号变体。异号取第一个数的符号，同号取差值的符号。使用三次 A2B、一次打包 AND 和一次单比特 B2A。 | `TotalOrder.lt_correct`, `TotalOrder.honest`, `TotalOrder.secure` |
| [`eq`, `ne`](../MpcUC/CrypTen/TotalEquality.lean) | UC · 全域变体。用模差在环上的绝对值判零，无需额外范围假设。 | `TotalEquality.signed`, `TotalEquality.secure`, `TotalEquality.agreement_iff` |
| [`sign`](../MpcUC/CrypTen/Sign.lean) | UC · `2[x>0]−1` 在零点取 −1。严格比较版本排除最小负数，先做 ReLU 的变体覆盖全域。可另行刷新份额。 | `Sign.secure`, `Sign.total_signed`, `Sign.distribution`, `Sign.Refreshed.secure` |
| [`where`](../MpcUC/CrypTen/Mux.lean) | UC · 单次乘法变体 `y + b(x−y)`。选择位重构为整数 0 或 1 时等价于条件选择。 | `Mux.secure`, `Mux.select` |
| [`min`, `max`](../MpcUC/CrypTen/Mux.lean) | UC · 在差值无溢出时比较并选择两个数中的最小值或最大值。只返回数值。 | `Extremum.secure`, `Extremum.signed` |
| [`relu`, `abs`](../MpcUC/CrypTen/Activation.lean) | UC · 用非负选择位计算覆盖所有字的有符号 ReLU。有符号绝对值排除最小整数。 | `Activation.secure`, `Activation.relu_signed_output`, `Activation.relu_decoded`, `Activation.abs_signed` |
| [`min`, `max`, `clamp`, `relu6`, `hardtanh`](../MpcUC/CrypTen/Clamp.lean) | UC · 全域两数极值与公开阈值裁剪。按正整数比例 `s` 精确解码，ReLU6 要求 `6s < 2^63`，Hardtanh 要求 `s < 2^63`。 | `TotalExtremum.secure`, `Clamp.secure`, `Clamp.relu6_decoded`, `Clamp.hardtanh_decoded` |
| [`wrap`](../MpcUC/CrypTen/Wrap.lean) | UC · 算法 1 使用新鲜掩码、掩码进位的份额及理想比较，计算无符号回绕次数。 | `Wrap.reconstruct_nat`, `Wrap.secure`, `Wrap.skip_probability` |
| [`div`](../MpcUC/CrypTen/Rescale.lean) | UC · 公开正除数，对有符号份额分别向零取整。理想结果依赖两份实际输入份额。 | `Rescale.secure`, `Rescale.error_lt_two`, `Rescale.wrap_identity` |
| [`A2B→shift→B2A`](../MpcUC/CrypTen/ViaBinary.lean) | UC · 将 XOR 份额上的本地运算用于加法分享。算术右移实现除以公开的 2 的幂并向下取整。 | `ViaBinary.secure`, `ViaBinary.floor`, `ViaBinary.rounding_example` |
| [`mul`, `square`, `dot`](../MpcUC/CrypTen/FixedProduct.lean) | UC · 对原始环乘积做一次定点缩放。精确乘积或完整整数内积在 64 位有符号范围内时，解码误差小于一个输出单位。 | `FixedProduct.secure`, `FixedProduct.signed`, `FixedProduct.decoded` |
| [`prod`](../MpcUC/CrypTen/Product.lean) | UC · 非空公开索引序列。可选环上连乘，或每步环乘后向下取整的固定顺序左折叠。 | `Product.raw_secure`, `Product.raw_honest`, `Product.fixed_secure`, `Product.fixed_honest` |
| [`max`, `min`, `max_pool2d`](../MpcUC/CrypTen/Extrema.lean) | UC · 单个非空公开窗口的极值，允许重复索引。证明结果来自输入，并在有符号序下大于等于或小于等于窗口内所有值。 | `Extrema.secure`, `Extrema.max_signed`, `Extrema.min_signed` |
| [`gather`, `index_select`, `narrow`, `take`, `t`, `transpose`, `pad`](../MpcUC/CrypTen/Layout.lean) | 通用模型 · 公开读取映射与公开常量填充已证 UC，另有显式转置恒等式。 | `Layout.secure`, `Layout.gather_eq`, `Layout.transpose_eq` |
| [`clone`, `cat`, `flatten`, `flip`, `permute`, `reshape`, `view`, `roll`, `squeeze`, `stack`, `unsqueeze`](../MpcUC/CrypTen/Layout.lean) | 通用模型 · 需指定输出到输入位置的公开映射。重复读取同一位置会保留相同的本地份额。 | `Layout.honest`, `Layout.repeated` |
| [`scatter`, `scatter_add`](../MpcUC/CrypTen/Scatter.lean) | UC · 公开索引和源顺序。覆盖模式取最后一次写入，累加模式把全部更新加到目标上。未写入位置保持原值。 | `Scatter.secure`, `Scatter.honest`, `Scatter.winner_agreement` |

## 如何选用底层算子

- **比较**　已知输入范围且减法不会溢出时，可用 `Compare` 与 `Relations`。原式 `eq/ne` 的精确例外是 64 位模差恰好为 `−2^63`。若没有范围保证，用 `TotalOrder` 和 `TotalEquality`，见[边界反例](FINDINGS.md#ct-07)。
- **份额分布**　本地操作保留实际份额。`sign` 的两份结果分别固定为奇数和偶数。若后续算法需要全环均匀分享，使用带额外理想预处理的 `Sign.Refreshed`。`Product` 和 `Extrema` 只有一个索引时返回原份额，多项时返回新鲜分享。
- **组合**　[`Parallel.joint`](../MpcUC/Parallel.lean) 对同一观察方合并独立随机的调用，输入可相关。[`WordGate.weighted`](../MpcUC/Weighted.lean) 从两个独立新鲜分享计算 `x+k·y`。模拟器先抽样本方 `y` 份额，再用最终本方份额恢复 `x` 份额，因而能保留每个比特的完整转换记录。两种构造都在一个外层分阶段服务内使用。

## 组合前要核对的三个问题

1. **符号如何判断？** [严格选择公式][act]为 `x · [x > 0]`。若通过 `0 − x` 的符号判断正数，在 $-2^{63}$ 处会出错。[`Logic.min_counterexample`](../MpcUC/CrypTen/Logic.lean) 给出反例，`Activation.strict_signed` 排除了该输入。本层使用 `x · (1 − [x < 0])`，零点乘积也正确，并避免了取负溢出。[前缀加法器](../MpcUC/CrypTen/SPK.lean)分别提供[理想 AND 版本](../MpcUC/CrypTen/SPKShares.lean)和保留二进制 Beaver 记录的版本。门调用数不表示通信轮数。
2. **舍入依赖什么？** `(1,1)` 和 `(2,0)` 都重构成 2，分别除以 2 后却重构成 0 和 1。[`Rescale.no_plain_certificate`](../MpcUC/CrypTen/Rescale.lean) 证明对这个 8 位除以 2 的算法，即使只要求无回绕时理想重构分布仅取决于明文，也无法获得相应证书。`wrap_sign_flip` 另给出了本地除法改变结果符号的 64 位实例。若在[算法 1][wrap] 中省略理想比较，则在均匀掩码下，**无符号回绕计数**出错的概率为 `x.toNat / 2^w`。这与前述有符号误差上界衡量的事件不同。
3. **观察方何时得到记录？** [`Sequential.joint`](../MpcUC/Sequential.lean) 需要能从本方输入模拟中间份额，且每一对有效中间份额都诱导相同的最终理想输出分布。子调用记录在结束时一并交付。本地除法版本使用 [`boundary_certified`](../MpcUC/Boundary.lean)，允许在开始时交付本方原始内积份额。早期记录含第一阶段记录和本地商。[`Beaver.Timing.early_rejected`](../MpcUC/CrypTen/BeaverTiming.lean) 证明，若提前交付本方三元组份额与待发的掩码差值，即使输出分布不变，也不能满足原来延迟交付输出的证书要求。这个反例针对特定披露时序。

[分阶段 UC 模型](../README.zh-CN.md#安全模型与适用范围)使用联合服务器，静态被动观察至多一个选定参与方，预言机调用有界，内部调用原子化。联合分布证明同时考虑双方输出份额与观察方视图。理想预处理、上表列出的理想调用和披露时序都是前提。恶意安全、任意逐消息调度与整张神经网络的端到端安全尚未覆盖。

## 仍需证明的部分

| 算子 | 下一项证明义务 |
| --- | --- |
| `argmax`, `argmin`, `max_pool2d` | 规定相等时的选择规则与秘密索引输出。证明多个重叠池化窗口的联合分布。 |
| `prod` | 逐步核对中间量范围，估计相对于实数连乘的累计误差。 |
| `mean`, `avg_pool2d`, `div` | 组合求和与除法。私有除数还需要倒数协议与输入域约束。 |
| `exp`, `log`, `reciprocal`, `sqrt`, `pow`, `pos_pow`, `cos`, `sin`, `erf` | 明确近似公式、迭代次数和输入区间，再证明解码误差。 |
| `sigmoid`, `tanh`, `softmax`, `log_softmax` | 组合近似与归约，控制分母及中间量范围。 |
| `norm`, `var`, `batchnorm` | 追踪各阶矩、方差、稳定常数和平方根倒数。 |
| `binary_cross_entropy`, `cross_entropy`, `dropout` | 明确合法概率范围，以及随机掩码的分布与可见性。 |

## 在本地复现

```sh
lake build MpcUC.CrypTen
./verify.sh
```

```lean
import MpcUC.CrypTen
open CrypTen

#check WordB2A.secure 64
#check RoundTrip.Additive.intermediate
#check LocalBinary.secure (w := 64) (.ashr 16)
#check Scatter.secure (fun i : Fin 8 => i) .overwrite 64
#check Relations.signed_iff binaryBeaver .eq
#check TotalEquality.secure binaryBeaver .eq
#check TotalOrder.secure binaryBeaver .lt
#check Sign.Refreshed.secure (Sign.total binaryBeaver)
#check Clamp.relu6_secure binaryBeaver 65536
#check Product.fixed_secure (0 : Nat) [1,2,3] 16
#check Extrema.secure binaryBeaver .upper (0 : Nat) [1,2,3]
#check FixedProduct.secure FixedProduct.mul 16
#check Layer.Floor.secure 16 128
#check Layer.Floor.decoded
#check Layer.Scaled.error_probability
```

[运行示例](../Demo.lean)使用固定随机带检查矩阵乘积、卷积、选择和边界值。[公理审计](../Audit.lean)覆盖项目导入的全部声明。

[paper]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Paper.pdf#page=5
[sup]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf
[table]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=11
[act]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=4
[wrap]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=2
