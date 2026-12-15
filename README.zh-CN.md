# MPC-UC Lean

**面向安全两方推理的 Lean 4 证明库** · [English](README.md) · [逐算法证明索引](docs/PROOFS.md) · [来源与引用](docs/REFERENCES.md)

MPC-UC Lean 让算子作者分别说明双方应计算什么、每方在什么时候可以看到哪些信息，以及调用者需要预留多少数值误差。上层协议可以通过组合定理复用已验证的算子。

第一期选取两篇论文作为案例，分别是 [SEAF](https://www.usenix.org/conference/usenixsecurity25/presentation/guo-hao-seaf) 和 [Efficient and High-Accuracy Secure Two-Party Protocols for a Class of Functions with Real-number Inputs](https://www.usenix.org/conference/usenixsecurity26/presentation/guo-hao)。本库将第二篇简称为 **GEO**。

**当前为私有审阅版。** 13 个编号算法各有两条 CSLib Frontier UC 证明。第一条用被动 GMW 实现定长参考函数。第二条把对应混合协议封装成[分阶段服务](docs/PROOFS.md#staged)，证明区分误差为零。第二条路径每个会话只开放一个被动观察视图，内部理想调用保持原子性。原始网络消息时序和部署用系数表的精度仍需单独验证。

![SEAF 和 GEO 复用算子规范，分别验证 GMW 实现、分阶段 UC 与数值误差](docs/architecture.zh-CN.svg)

## 复现验证

安装 Git 和 [elan](https://github.com/leanprover/elan)。仓库处于私有状态时需要读权限。使用源码压缩包时，直接进入解压后的根目录，从第三行开始。

```sh
git clone https://github.com/geralt-tian/mpc-uc-lean.git
cd mpc-uc-lean
lake exe cache get
./verify.sh
```

Mathlib 缓存下载可选。首次运行需要联网和足够的磁盘空间。复现请保留已提交的 [Lake 锁文件](lake-manifest.json)，运行 `lake update` 可能改变依赖解析结果。

[验证脚本](verify.sh) 会构建整库、运行 [Demo.lean](Demo.lean) 并执行 [Audit.lean](Audit.lean)，将警告视为错误。如果入口漏掉某个项目模块，或任一项目声明传递依赖了 `propext`、`Classical.choice`、`Quot.sound` 以外的公理，审计就会失败。脚本还逐一检查了 13 个 GMW 和 13 个分阶段 UC 定理、两项本地移位变体及反例。[验证记录](checks.txt) 覆盖 94 个项目模块，其中的定理常量计数包含编译器生成的辅助声明。

### 查看定理与示例

```lean
import MpcUC

#check Study.SEAF.Staged.alg2
#check Study.GEO.Staged.alg4_shift
#check Study.GEO.Staged.alg4_shift_ulp
#check Study.Papers.staged_compose
#check Study.SEAF.Circuit.alg2
#check Study.GEO.Circuit.alg1
#print Study.Upstream.GMW.Secure
#check Study.Upstream.GMW.Secure.compose
#check Study.GEO.Circuit.alg5_ulp
```

运行 `lake env lean Demo.lean` 可以直接计算小例子。示例调用定长函数和本地调度器，电路综合部分给出存在性证明。

| 计算 | 输出 | 可以检查什么 |
| --- | --- | --- |
| SEAF 对 8 位份额 (100, 155) 和 (100, 156) 求标志位 | `1`、`2` | 有符号和是 −1 和 0，对应打包后的 01 和 10。 |
| GEO 对 4 位份额 (0, 0) 和 (1, 15) 求 MW | `0`、`1` | 两对份额都重构为零，MW 却不同，因此要保留有序输入份额。 |
| 两方分别提供掩码后计算 ReLU | `0`、`7` | 重构值等于有符号输入与零的最大值。 |
| [交错调度两个算子](MpcUC/Example.lean) | `1 / 2` | 调用者根据早期观察选择分支，再按相反顺序交付结果。 |
| [分阶段 SEAF 2](Demo.lean) | `1` | 示例输入下，网络观察为空、提前轮询无输出且最终重构正确的联合概率。 |

## 证明了什么

### 1. 可组合的 GMW 参考实现

[基于 CSLib 的电路综合](MpcUC/Upstream/Synthesis.lean) 为定长函数构造布尔电路的存在性证明。[GMW 适配层](MpcUC/Upstream/GMW.lean) 证明同一电路同时计算带掩码的实现函数与参考函数，再调用 [Frontier 的被动 GMW 定理][gmw]，得到针对安全函数求值理想功能 `fsfe (masked ref)` 的 `UC.Realizes`。按真值表综合可能需要指数数量的门，当前结论不提供实用门数或通信开销估计。

输出字长为 *k* 时，双方分别把私有掩码贡献 *r*、*s* 附在各自的输入后面。输出按下式分配。

```text
m  = (r + s) mod 2ᵏ
y₀ = m
y₁ = (ref(q) − m) mod 2ᵏ
```

对任意掩码都能正确重构。固定其中一方的贡献，另一方独立均匀采样，就能得到理想的份额联合分布。调用者负责提供新鲜随机性，UC 定理本身不会强制调用者正确采样。SEAF 的多个标志位在这条路径中打包成一个字，再做加法分享。

[上游 UC 模型][emu] 采用静态腐化，并限制每次激活的预言机调用次数。GMW 构造固定参与方按协议执行，使用被动理想 OT，允许调度和中止。若已证明外层协议在理想算子下实现目标功能，且给出了外层调用次数上界，就能用 `Secure.compose` 替换**整个算子**。存在腐化方时，该定理不支持直接替换 GMW 内部的 OT。本库没有证明这一模型与一般计算型 UC 等价。

### 2. 专用协议的分阶段 UC 证明

[服务](MpcUC/Upstream/Staged.lean)允许双方各私下提交一次。网络可以启动、完成或中止会话。启动时选择一方，仅在该方已被静态腐化时才向网络开放其早期和交付记录。即使双方都被腐化，该接口也只开放一方的记录。每方只能轮询自己的输出。解码是否成功是公开的，可能取决于双方的联合输入，例如 GEO 5 会检查重构值是否非负。

[提升定理](MpcUC/Upstream/Lifting.lean)从算子证书提取在线模拟器。它保存后续计算，等理想功能交付后段信息时才执行。通过状态核证明，任意环境在真实执行（虚拟对手）和理想执行（模拟器）中的最终输出比特同分布，再由 Frontier 的虚拟对手定理得到区分误差为零的 `RealizesWithin`。[采样器](MpcUC/Upstream/Sampling.lean)把有限抛币树打包为一次均匀采样，调用次数上界不限制随机带长度或本地计算量。

[Operator.compose](MpcUC/Upstream/Operators.lean)允许一次替换固定数量、独立寻址、类型各异的会话。调用者提供调用次数上界，以及使用理想服务时的实现证明。[Run.lean](MpcUC/Upstream/Run.lean)另行验证实际客户端在无中止调度下的正确性，包含一次提前轮询。对手仍可阻止完成。

**复用前请核对两个边界。**

- **GEO 2** 的[两个独立调度的字 OT](MpcUC/Upstream/Comparison.lean)在合法输入、指定诚实调度下与分阶段服务的双方输出及单方视图联合同分布。这里的视图由证明者从最终 OT 记录中提取。在另一种调度下，发送方可以在接收方提交前取回本方份额。若理想功能必须等待，环境仅凭交付时序就能以[优势 1 区分两者](MpcUC/Upstream/RawGate.lean)。
- **GEO 4 和 6** 的精确截断版按常规披露本方输入与输出。逐份额右移版的[理想功能](MpcUC/Upstream/ShiftLeak.lean)启动时还要提供本方三行份额中被丢弃的低位。[两个零输入反例](MpcUC/Upstream/ShiftPrivacy.lean)说明，在独立新鲜掩码下，只凭本方输出份额可能无法模拟本方视图与双方输出的相关性。这一结论不能直接推出可以恢复明文。

其他证明涉及以下模型。

| 模型 | 已验证实例 | 适用范围 |
| --- | --- | --- |
| [Frontier MPC](MpcUC/Upstream/Composition.lean) | SEAF 2 的 `seaf_joint` | 双方输出、一方的比较视图和 OT 视图与模拟分布完全一致。假设理想比较与判等、理想四选一 OT。 |
| [Frontier UC](MpcUC/Upstream/UC.lean) | GEO 2 的 `replace_ot_sfe`、`honest_correct` | 在同一个门内替换两个字 OT，验证给定调度下的重构。 |
| [本地完美模拟](MpcUC/Operator.lean) | [SEAF 2 与 GEO 1 的组合](MpcUC/Papers.lean)，`Papers.extend` | 对任一固定被动观察方，允许执行路径有限的自适应调用者提交两方输入份额并接收两方输出。模拟器只能按规定时序获得披露信息。 |
| [本地交互式机器](MpcUC/Interactive.lean) | SEAF 2 与 GEO 2 的 `Papers.messages` | 按会话交错调度理想调用。这里的 SEAF 使用两个方向相反的二选一 OT，每个 OT 内部保持原子性。 |

本地模型的量词顺序是**对每个观察者，存在同一个模拟器，适用于所有环境**。[上下文替换定理](MpcUC/Context.lean) 允许上层调用者持有私有状态。独立掩码的理想回复仍是模型假设，需要具体子协议另行证明。提升定理适用于指定的服务接口。单条轨迹的分布等式无法证明可以更换网络调度。

### 3. 功能与数值正确性

| 算法 | 已覆盖的运算 | 主要条件 |
| --- | --- | --- |
| [SEAF 1–4](MpcUC/Upstream/SeafGMW.lean) | 单区间、DReLU 与负一判断、两类分段区间 | 有符号端点、精确截断、公开区间在表示范围内。 |
| [SEAF 5–7](MpcUC/SeafCombined.lean) | 动态精度、分段仿射求值、分支选择与奇偶恢复 | [选参](MpcUC/SeafPrecision.lean) 在给定有限候选和整数网格上优化。拟合成功且满足可表示条件时，网格误差至多 ε+1 个单位。组合电路固定公开舍入位，外侧分支和折叠另需误差界。 |
| [GEO 1–3](MpcUC/Upstream/GeoGMW.lean) | MW 的三条分支、转换、有符号向下取整除法 | 保留有序份额、满足有符号范围。转换需整除条件，除法要求正除数和足够的余数位宽。受输入条件保护的电路在域外返回零。 |
| [GEO 4–6](MpcUC/GeoTables.lean) | 幂、范围缩减指数和正弦 | [实数恒等式](MpcUC/Upstream/Real.lean) 与定点查表分别验证。精确截断与逐份额右移分别有分阶段证书，固定随机带电路另外保留进位项。 |

[查表误差定理](MpcUC/Upstream/TableAccuracy.lean) 把幂函数的三个因子或正弦的六个因子的误差传递到重构结果。设按输出单位计算的因子误差预算为 *E*。在有符号范围条件下，精确截断的总误差小于 *E* + 1，逐份额右移的总误差对所有行掩码都小于 *E* + 2。正弦还要求分组加减法不溢出。范围缩减指数可以直接使用精确截断的指数表。

**建议重点复核三个边界。** SEAF 6 按印刷公式代入 ELU 零点会得到 1，[已证明的版本](MpcUC/SeafSelectors.lean) 按式 (4) 以左分支为基准，得到 0。[GEO 1](MpcUC/GeoCompare.lean) 避开无法用原位宽表示的哨兵值，并给最大商保留足够位数。[GEO 5](MpcUC/GeoRangeArithmetic.lean) 的 DReLU 判断减去一个编码单位，以实现严格截断。

当 *x* = 8、*f* = 12、字长为 17 时，修正后的截断分支输出零。按精确实数指数值计算，误差严格介于 1.37 和 1.375 个输出单位之间。若把参考值取到最近的百万分之一，误差为 **1.37216 ULP**。这一结论只涉及截断点。[保留分支的误差界](MpcUC/Upstream/Error.lean) 显式计入查表、系数、平移和向下取整的误差，并覆盖[电路输出重构](MpcUC/Upstream/GeoAccuracy.lean)。论文的整体实测最大误差仍需具体表和运行参数才能复现。

## 怎样新增算子

可以从[完整 ReLU 示例](MpcUC/Examples/Relu.lean)开始。它对任意字长证明有符号最大值与 UC 参考实现，还用 −1 排除了错误的无符号实现。

1. 独立定义理想函数，说明输入编码、有符号范围、溢出、域外返回值和输出分享方式。
2. 实现定长计算，证明逐点等价，再应用 `Study.Upstream.GMW.certify` 得到参考实现的 UC 证明。近似函数还要指定参照值和误差上界。
3. 要验证分阶段实现，列出理想资源与各方可见事件。证明[私有输入解码](MpcUC/Upstream/Decoders.lean)与[披露时序](MpcUC/Operator.lean)满足规范，并分别构造两方的模拟证明。用 `bundle` 封装解码器与证书，就能复用 UC 实现、诚实执行正确性与异构组合定理。
4. 通过 [MpcUC.lean](MpcUC.lean) 导入新模块，添加反例测试，运行 `./verify.sh`，在[证明索引](docs/PROOFS.md)记录模型和未消除的假设。

下面以 [Demo.lean](Demo.lean) 中的 SEAF 2 为例。新增算子时替换解码器和证书即可。

```lean
import MpcUC
open Study PortUC.Bridge.Staged

def flags := bundle SEAF.Request.inputs SEAF.OT.accepted

example : Cslib.Crypto.Protocols.UC.Realizes flags.protocol flags.ideal :=
  flags.realization

#check Operator.run_correct
#check Operator.compose
```

## 依赖与学术引用

[Lean 4.37.0-rc2](lean-toolchain) · [CSLib `25276c4`][cs] · [CSLib Frontier `7c25159`][fr] · [Mathlib `0c200c9`][ml]

CSLib 提供秘密分享定义、概率工具和电路综合。Frontier 提供 MPC、GMW 与 UC 定理。Mathlib 提供实分析基础。[引用指南](docs/REFERENCES.md) 列出了原作者、固定提交的定理链接、Apache-2.0 许可与声明，以及两篇论文的书目信息。引用本库结果时请同时注明相关论文、上游结果和本库提交号。

## 后续计划

- **补全专用协议。** 把原子调用细化为可独立调度的消息，匹配实际交付时序，验证部署使用的系数表，贯通各次截断的误差界，并建立实现代码轨迹与 Lean 程序的对应关系。
- **扩展通用算子。** 覆盖算术与布尔分享、A2B/B2A、比较、截断、查表、乘法、矩阵乘、卷积和池化。分别记录正确性、通信量与轮数。
- **组合完整推理工作负载。** 增加 GELU、sigmoid、tanh、倒数、平方根倒数、softmax、归一化与注意力，跨层传播缩放、范围和误差。
- **扩展安全模型。** 形式化预处理及复用条件，比较 OT、VOLE 和乘法三元组方案，分别刻画半诚实、恶意、多方及计算安全保证。每次扩展需明确假设与组合定理。

[cs]: https://github.com/leanprover/cslib/tree/25276c4f91decbefca686493af028a1319b293a0
[fr]: https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf
[ml]: https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc
[gmw]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/Concrete.lean#L223-L231
[emu]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Emulation.lean#L183-L224
