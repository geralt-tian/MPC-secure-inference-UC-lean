# MPC secure inference UC lean

**用 Lean 4 证明安全推理算子的正确性与通用可组合（UC）安全** · [English](README.md) · [协议作者指南](docs/AUTHORING.zh-CN.md) · [证明索引](docs/PROOFS.md) · [CrypTen 算子拆解](docs/CRYPTEN.zh-CN.md) · [依赖与引用](docs/REFERENCES.md) · [未来工作](#未来工作)

MPC secure inference UC lean 面向设计和验证多方安全计算（MPC）推理协议的开发者。当前支持**两方推理**。先为算子定义理想功能，证明具体协议在允许的披露范围内实现它。上层协议只需针对理想功能证明一次，就能通过组合定理复用符合接口的实现。

例如，替换一层中的定点乘法协议时，上层证明可以继续使用原来的理想乘法。新实现须满足原有的输入、输出和披露时序约定。如果截断方式或输出精度改变，就要重新检查数值误差界。

![安全推理证明框架。分阶段协议与 GMW 电路分别支持 UC 组合，重构后的数值性质单独证明。](docs/architecture.zh-CN.svg)

## 从哪里开始

| 你要验证的对象 | 你需要证明什么 | 可复用的结果 |
| --- | --- | --- |
| 已有的随机化协议 | 只用规定时刻的理想披露，模拟单方视图并保持它与双方输出的联合分布 | [分阶段 UC 实现与组合](MpcUC/Upstream/Operators.lean) |
| 一个定长函数 | 实现与独立参考定义在所有输入上相等 | [被动 GMW 电路实现](MpcUC/Upstream/GMW.lean) |
| 定点或近似计算 | 明确重构值的编码和范围，证明舍入规则与误差界 | [定点算术](MpcUC/FixedPoint.lean)与[误差传播](MpcUC/Upstream/Error.lean) |
| 调用多个算子的协议 | 调用次数有界，使用理想算子时能实现上层目标 | [异构会话组合](MpcUC/Upstream/Operators.lean) |

前两条路径证明的理想接口不同。GMW 适合先建立可验证的参考实现。要分析某个优化协议实际产生的观察记录，请走分阶段协议路径。两条路径都需要单独说明数值含义。

## 从模板开始证明自己的协议

安装 Git 和 [elan](https://github.com/leanprover/elan)。Mathlib 缓存下载可选。使用源码包时，在解压目录从第三行开始。

```sh
git clone https://github.com/geralt-tian/MPC-secure-inference-UC-lean.git
cd MPC-secure-inference-UC-lean
lake exe cache get
lake build
cp -i MpcUC/Examples/PrivateAnd.lean MyGate.lean
lake env lean -DwarningAsError=true MyGate.lean
```

跟着[协议作者指南](docs/AUTHORING.zh-CN.md)，先改两行，把[私有 AND 模板](MpcUC/Examples/PrivateAnd.lean)改成 OR，再换成自己的协议。示例假设一次原子化的理想 OT，双方各得一份结果的异或份额。

1. **写规格**。用 [`Contract`](MpcUC/Authoring.lean) 定义合法输入、独立的理想输出分布，以及每个理想结果都必须满足的关系 `post`。
2. **证明正确性**。在 `real` 中描述双方输出和各自在启动、完成时看到的记录。用 `correct` 覆盖每条随机分支，`contract.honest` 就能推出指定的诚实执行存在返回值，且所有返回值都正确。这一步不依赖安全性证明。
3. **证明安全性**。编写模拟器 `plan`，启动时只能使用本方输入，完成时才能使用本方输出。在 `joint` 中证明联合分布相同，库会由此构造证书、可复用算子和分阶段 UC 定理。

**证明卡住时**，用 [`contract.mismatch`](MpcUC/Diagnostics.lean) 在小规模合成输入上找出概率不同的具体事件。模拟器失败可以换一种构造。如果[证明了输出分布或披露规则的反例](MpcUC/Examples/PrivateAndFailures.lean)，则可以排除该实现对当前规格的所有 `Certified` 证书。

### 再试任意字长的例子

```sh
lake env lean -DwarningAsError=true docs/examples/Refresh.lean
```

[公开系数乘法与份额刷新](docs/examples/Refresh.lean)是一个独立示例。双方持有加法份额 `x₀` 和 `x₁`，希望在不公开秘密值的情况下乘以公开整数 `c`。所有运算都在模 2ʷ 的环上进行。假设理想分发方在完成时提供一对新鲜的零份额 `(r, −r)`。

```text
y₀ = c · x₀ + r
y₁ = c · x₁ − r
y₀ + y₁ = c · (x₀ + x₁)  mod 2ʷ
```

运行结果为 `(243, 22, 9)`。在 8 位环中，输入份额 `(250, 9)` 重构为 3。取 `c = 3`、`r = 5`，输出份额重构为 9。取 `c = 1` 就可以在保持秘密值的同时刷新份额。

这个例子的关键在于**何时能看到掩码**。启动时，模拟器只拿到本方输入 `xᵢ`。完成时，它收到本方输出 `yᵢ`，便可算出本方掩码 `yᵢ − c · xᵢ`。若提前发放掩码，本方也就能提前知道输出。此时需要重新检查理想功能的披露时序。示例保留了对理想分发方的假设。

## 自定义理想功能和模拟证明

### 1. 先定义理想功能

[`PortUC.Spec`](MpcUC/Operator.lean) 包含四项约定。`ideal` 指定输出份额与允许披露的信息，`post` 说明合法输出应满足的关系，`sound` 证明理想采样器的每个可能输出都满足该关系，`stable` 证明选择观察哪一方不会改变双方输出的联合分布。

最常见的起点是 `Spec.ofShares`。先写输出采样器，再指定每方可见的输入、输出以及各自的披露时间。审阅这些投影时，尤其要检查是否无意中允许了对方的份额或未公开的中间值。

### 2. 证明实现可模拟

[`Port Q O E T`](MpcUC/LocalLaw.lean) 表示从请求 `Q` 到 `Draw (O × E × T)` 的随机程序。`O` 是调用者得到的输出，`E` 和 `T` 是选定一方在启动和完成时看到的记录。用 `Bool → Port …` 分别描述两方视图。

| 证明步骤 | 证明义务 | [示例](docs/examples/Refresh.lean)中的声明 |
| --- | --- | --- |
| 功能正确性 | 对每个合法输入和每个掩码证明重构公式 | `reconstruct` |
| [联合分布](MpcUC/LocalLaw.lean) | 实际输出和视图的联合分布与模拟结果一致 | `simulate`、`joint` |
| [披露时序](MpcUC/Stages.lean) | 模拟器能先生成早期记录，再用后续披露完成模拟 | `plan`、`certified` |
| [私有输入](MpcUC/Upstream/Decoders.lean) | 两份提交恰好在对应同一合法请求时解码成功 | `Inputs.pair` 或自定义 `Inputs` |
| [机器执行](MpcUC/Upstream/Run.lean) | 诚实客户端完成后，每一对可能的输出都满足后置条件 | `honest_output` |

常用做法是用 `LocalLaw.delay` 把 `LocalLaw` 和 `SplitLaw` 合成为每一方的 `Refines`，再构造 `Certified`。对于理想子调用独立返回新鲜掩码份额、最后只做线性修正的协议，还可使用 [`Shared.Plan` 与 `Shared.accepted`](MpcUC/Shared.lean)。

**为什么要检查联合分布？** 一个实现始终返回两个零份额，也能正确重构零，却不满足均匀分享的要求。另一个实现可以保持输出分布不变，同时在早期记录中暴露秘密。[两个 Lean 反例](MpcUC/Rejection.lean)分别排除了这些实现。

### 3. 获得 UC 实现并组合

下面的通用定理适用于任何符合接口的两方算子。`inputs` 是带证明的解码器，`cert` 是协议证书。`bundle` 把它们封装为可复用的 `Operator`。

```lean
import MpcUC
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

example {A B Q I J E T : Type} (inputs : Inputs A Q)
    {s : Spec Q (B × B) I J} {P : Bool → Port Q (B × B) E T}
    (cert : Certified s P) :
    Realizes (server inputs.decode P).protocol
      (server inputs.decode s.ideal).functionality :=
  (bundle inputs cert).realization
```

框架先从本地证书[提取在线模拟器](MpcUC/Upstream/Extract.lean)，再通过[状态核与虚拟对手定理](MpcUC/Upstream/Lifting.lean)得到 Frontier UC 结论。对每个满足调用上界的对手 A，都存在一个同样受调用上界约束的模拟器 S，使下式对所有允许的环境 Z、静态腐化集合、安全参数和辅助输入成立。

```text
Pr[Exec(protocol, A, Z) = 1] = Pr[Exec(ideal, S, Z) = 1]
```

式中比较的是环境最终输出 1 的概率。同一个模拟器要适用于所有允许的环境。[`Staged.realizesWithin`](MpcUC/Upstream/Operators.lean) 给出零区分误差。[`Operator.run_correct`](MpcUC/Upstream/Run.lean) 单独验证诚实、无中止调度下的输出。

上层协议可以按需选用下列定理。

- 对调用次数有界的调用者，**`Operator.replace`** 允许把固定数量、独立寻址的理想会话替换为对应实现。各会话可以有不同的类型、字长和披露规则。
- 如果已经证明调用者使用理想服务时实现目标功能，**`Operator.compose`** 可以把该证明转移到替换后的协议。见[示例中的 `compose`](docs/examples/Refresh.lean)。上层仍需检查算子之间的输入输出是否匹配，包括份额格式和数值范围。

## 用 GMW 构造定长函数的参考实现

[ReLU](MpcUC/Examples/Relu.lean) 在原字长内将双方份额相加，通过符号位决定是否置零。独立参考定义是有符号最大值 `max(0, x)`。下例对任意位宽复用其算术证明。

```lean
import MpcUC
open Study.Examples.Relu Study.Upstream.GMW

example (w : Nat) : Secure (impl w) (spec w) := by
  apply certify
  intro q
  rw [spec, ← exact_signed, BitVec.ofInt_toInt]

#eval (impl 8 (100#8, 155#8)).toInt
#eval (impl 8 (100#8, 163#8)).toInt
```

两个输出分别是 0 和 7。[`certify`](MpcUC/Upstream/GMW.lean) 通过[布尔电路综合](MpcUC/Upstream/Synthesis.lean)和 [Frontier 的被动 GMW 定理][gmw]证明存在实现 `fsfe (masked ref)` 的电路协议。双方各自提供掩码贡献，至少一方独立均匀采样时，可用 `fresh` 证明输出是均匀加法分享。`Secure.compose` 支持替换整个算子。真值表综合的门数可能随位宽指数增长。

## 数值正确性如何衔接

先证明在有限环中重构得到哪个字，再解释这个字代表的实数。对具有 `f` 个小数位的有符号字 `z`，解码值为 `z.toInt / 2^f`。一个输出单位（ULP）等于 `2^(-f)`。

- [`FixedPoint.product` 和 `signed_shift`](MpcUC/FixedPoint.lean)分别处理全宽有符号乘法和算术右移。负数右移对应向下取整。
- [`product_ulp` 和 `ulp_triangle`](MpcUC/Upstream/Error.lean)把因子误差与舍入误差传到最终输出。对于满足[范围条件](MpcUC/Upstream/Rounding.lean)的表项，若截断前的误差至多为 `E` 个输出单位，精确向下取整的误差小于 `E + 1`，双方分别右移自己的份额时还要计入低位进位，误差小于 `E + 2`。

UC 组合保留给定理想功能的安全结论。跨层推理时，还要证明上一层的输出满足下一层的输入域、缩放和精度要求。

## 安全模型与适用范围

当前使用 CSLib Frontier 的[统计 UC 模型][emu]，采用静态腐化，限制每次激活的预言机调用次数。[有限随机带采样](MpcUC/Upstream/Sampling.lean)的调用次数上界不限制随机位数或本地运行时间。

- [分阶段服务](MpcUC/Upstream/Staged.lean)持有联合状态。双方分别私下提交一次并轮询自己的结果。网络能启动、完成或中止，会看到解码是否成功。启动时网络可以选择一方。只有该方已被静态腐化，网络才能看到其记录。即使双方都已腐化，每个会话也只开放一方的记录。内部理想调用保持原子性。要允许逐消息调度，需要另证对应机器的安全性。
- GMW 使用被动理想 OT，双方按协议计算。有腐化方时，整个算子的替换定理不能直接用于其内部 OT。具体密码原语、恶意安全和生产代码与 Lean 机器的一致性需要各自的证明。

## 已验证案例

[**算法问题与模型修改记录**](docs/FINDINGS.md)逐项列出触发反例的输入、Lean 中采用的修改、仍需满足的前提和对应定理，也记录论文已说明的近似误差与尚未解决的 UC 问题。

**[CrypTen 算子拆解](docs/CRYPTEN.zh-CN.md)** · 两方算法模型覆盖 Beaver 张量乘法、双向整字分享转换、有符号比较、裁剪、公开索引归约和单个 ReLU 输出。[问题记录](docs/FINDINGS.md#ct-07)区分了论文的减法比较与本库的全域比较变体。

[单个神经元](MpcUC/CrypTen/Layer.lean)支持任意向量长度。采用本地除法时，理想接口允许观察方得到本方原始内积份额，另有[数值误差概率上界](MpcUC/CrypTen/Accuracy.lean)。[通过分享转换实现的变体](MpcUC/CrypTen/FixedProduct.lean)采用除以 2 的幂并向下取整的规则，只需披露本方初始输入和最终输出。输入和权重按 `2^s` 编码，且精确整数内积在 64 位有符号范围内时，解码误差严格小于 `2^(−s)`。

[SEAF](https://www.usenix.org/conference/usenixsecurity25/presentation/guo-hao-seaf) 和 [GEO](https://www.usenix.org/conference/usenixsecurity26/presentation/guo-hao) 是框架的首批应用，涵盖区间判断、动态精度、除法、指数和正弦等 13 个编号算法。每个算法都有 GMW 参考实现和分阶段混合协议证明。[逐算法索引](docs/PROOFS.md)记录了原文差异、交付时序反例、本地右移的额外披露和数值前提。原始网络消息及部署用查表数据仍需单独验证。

## 复现与引用

```sh
./verify.sh
```

[脚本](verify.sh)构建项目、运行 [Demo.lean](Demo.lean) 并执行[公理审计](Audit.lean)，将警告视为错误。[验证记录](checks.txt)覆盖 139 个项目模块，允许的公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。上面的独立教程通过单独的 `lake env lean` 命令运行。复现时请保留 [Lake 锁文件](lake-manifest.json)。

[Lean 4.37.0-rc2](lean-toolchain) · [CSLib `25276c4`][cs] · [CSLib Frontier `7c25159`][fr] · [Mathlib `0c200c9`][ml]

本库维护推理算子的接口、模拟证明、数值界与适配层。CSLib 提供秘密分享、概率和电路综合，Frontier 提供 MPC 与 UC 定理，Mathlib 提供实分析。[引用指南](docs/REFERENCES.md)列出上游贡献者、定理链接、Apache-2.0 许可和相关论文。引用时请注明所用定理、前提和本库提交号。

<a id="后续计划"></a>

## 未来工作

下一步将从单个输出扩展到**不同 MPC 框架中推理计算图的 UC 安全性和端到端正确性**。先研究多输出的全连接层，输入 `x` 和权重 `W` 都保密。把 CrypTen 的 ReLU 算法换成 SCI 的算法后，能否复用整层的证明？

```text
(x, W) → 安全矩阵乘法 → 恢复定点缩放因子 → ReLU → 仅向授权方交付结果
```

对每张计算图，我们会写明论文算法及所用变体、位宽与缩放因子、谁持有输入以及谁能看到结果。

| 目标框架 | 下一步的 Lean 证明 | 在计算图中检验什么 |
| --- | --- | --- |
| [CrypTen][crypten] | 组合矩阵乘法、向量缩放与激活。从单窗口极值推进到秘密索引输出、重叠窗口池化与 Softmax。 | 保留各输出份额间的相关性，证明任一坐标超出数值容差的概率上界。 |
| [SHAFT][shaft] | 复用接口兼容的 CrypTen 算子，形式化[带输入裁剪的常微分方程（ODE）Softmax 和基于傅里叶级数的 GELU][shaft-paper]。 | 从注意力计算 `softmax(QKᵀ / √d) V` 开始，逐步验证一个 Transformer 块，分别估计裁剪、函数近似和定点运算的误差。 |
| [EzPC / SCI][sci] | 在理想不经意传输（OT）假设下，形式化 [CrypTFlow2][ctf2] 环上计算后端的比较、ReLU 和截断协议。 | 先在上述全连接层中替换 ReLU，再验证包含卷积和池化的计算块。 |

### 怎样才算通过验证？

1. **UC 安全性**。先考虑两方半诚实模型，至多一方被静态腐化。明确预处理假设、公开的张量形状和其他信息的披露时机。证明各协议实现对应的理想功能，再证明调用这些理想功能的计算图是安全的。核对接口兼容性和调用次数上界后，用 [`Operator.compose`](MpcUC/Upstream/Operators.lean) 组合。
2. **正确性**。证明输出份额的重构值符合独立的定点规格。对近似算子，先证明协议实现了指定的近似函数，再在给定输入范围和无溢出条件下，逐层推导最终解码值相对实数参考函数的误差界。涉及随机舍入时，给出误差超界的概率。
3. **算法范围**。把定理对应到论文公式，写清电路、理想资源和允许的观察记录。单独说明选择位改写、额外披露等变体。软件实现一致性不在验收范围内。

**跨框架复用的判据**是两个实现满足同一理想功能，包括份额分布、缩放因子和披露时机。即使两个 ReLU 都能重构出相同的明文值，如果其中一个提前公开了规格要求保密的输入符号位，就无法直接复用原有的隐私证明。

后续将扩展到私密查表、倒数、平方根倒数和归一化，验证部署使用的系数表，统计通信量和轮数。安全模型方面将研究基于 VOLE 的预处理、恶意安全、多方协议和计算 UC 安全。

[crypten]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Paper.pdf
[shaft]: https://github.com/andeskyl/SHAFT
[shaft-paper]: https://www.ndss-symposium.org/ndss-paper/shaft-secure-handy-accurate-and-fast-transformer-inference/
[sci]: https://github.com/mpc-msri/EzPC/blob/master/SCI/README.md
[ctf2]: https://arxiv.org/abs/2010.06457
[cs]: https://github.com/leanprover/cslib/tree/25276c4f91decbefca686493af028a1319b293a0
[fr]: https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf
[ml]: https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc
[gmw]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/Concrete.lean#L223-L231
[emu]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Emulation.lean#L183-L224
