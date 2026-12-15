# 给自己的两方协议写 Lean 证明

[English](AUTHORING.md) · [项目首页](../README.zh-CN.md) · [可复制的完整证明](../MpcUC/Examples/PrivateAnd.lean) · [四种失败情形](../MpcUC/Examples/PrivateAndFailures.lean)

写完一个协议后，应该能分别回答两个问题。诚实执行一定能返回满足规格的结果吗？只知道理想功能允许披露的信息，能否模拟一方看到的全部记录，并保持它与双方输出之间的关联？

[`Contract`](../MpcUC/Authoring.lean) 把这两个问题分开。第一条证明可以独立完成，即使第二条遇到反例也仍然有效。

```text
inputs + sample + post + sound ───▶ Contract
real + post ──▶ correct ──────────▶ honest
real + Contract + plan ──▶ joint ─▶ certified ─▶ operator ─▶ secure
```

## 1. 先确定证明范围

在写 Lean 之前，给自己的协议填一遍下表。右栏是贯穿本教程的私有 AND 协议。

| 请在自己的协议里写明 | 私有 AND 示例 |
| --- | --- |
| 谁提交什么？哪些输入合法？ | Alice 提交位 `x`，Bob 提交位 `y`，四种组合都合法。 |
| 谁拿到什么？输出应服从什么分布？ | 两人各得一份。第一份是新鲜均匀位 `r`，第二份是 `r ⊕ (x ∧ y)`。 |
| 如何独立判断答案对错？ | 将两份输出异或，结果必须等于 `x ∧ y`。 |
| 启动和完成时各方看见什么？ | 启动时仅见自己的输入。完成时 Alice 看到掩码和两条备选消息，Bob 看到选中的消息。 |
| 依赖什么资源？谁能被观察？ | 假设一次原子化的[理想二选一 OT](../MpcUC/IdealOT.lean)。按协议执行，每个会话最多观察一个静态腐化方。 |

标准接口在启动时向模拟器提供本方提交，在完成时提供本方输出。网络还看得到阶段和解码是否成功，可中止会话。若协议允许额外披露，先写清原因与时机，再直接使用 [`PortUC.Spec`](../MpcUC/Operator.lean)。若各条消息能被独立调度，需要另建消息级机器。若只有一个定长函数，可以从 [GMW 参考电路](../MpcUC/Examples/Relu.lean)开始。

## 2. 用两行改动完成第一次迁移

按[安装说明](../README.zh-CN.md)准备好环境。在仓库根目录选一个尚未使用的文件名，先完整运行模板。

```sh
lake build
cp -i MpcUC/Examples/PrivateAnd.lean MyGate.lean
lake env lean -DwarningAsError=true MyGate.lean
```

在副本中把开头和结尾的 `Examples.PrivateAnd` 都改成 `MyGate`。尝试将 AND 改成 OR，每改一处就重新运行上面的最后一条命令。

1. 先把 `target` 的函数体从 `x && y` 改成 `x || y`。此时 `correct` 和 `joint` 的证明失败。取 `x = false, y = true`，原协议的输出重构为假，新规格要求真。
2. 再把 `offer` 的函数体从 `(r, r ^^ x)` 改成 `(r ^^ x, !r)`。当 `y` 为假，Bob 收到 `r ⊕ x`，重构得到 `x`。当 `y` 为真，Bob 收到 `¬r`，重构得到真。两项证明都能重新通过，`plan` 仍用 Alice 的输入和输出重建备选消息。

这是对同一接口的练习。提交自己的结果前，还要更新顶部的协议说明，检查下表中的每个定义是否与自己的协议一致。

## 3. 逐项换成自己的协议

| 模板中的位置 | 要写或证明的内容 | 可复用的部分 |
| --- | --- | --- |
| `contract.inputs` | `Contract A Q B` 中，`A` 是单方提交类型，`Q` 是合法联合请求，`B` 是单方输出。 | 任意组合都合法时用 `Inputs.pair`。有范围限制或公共参数时，用 [`Inputs.exact_input`](../MpcUC/Upstream/Decoders.lean) 证明解码恰好接受合法编码。 |
| `target`、`post`、`sample` | 独立定义目标函数、合法结果和理想输出分布。证明 `sound` 对采样树的每个叶子成立。 | `contract.spec` 生成本方披露投影并证明选择观察方不改变输出分布。 |
| `step`、`real` | 对两个观察方分别建模。`p = false` 对应 Alice，`true` 对应 Bob。`real p q` 联合采样双方输出、启动记录、完成记录。 | 用 `Draw.pure`、`Draw.coin` 和 `Draw.bind` 表示有限随机过程。用同一次抽样保留相关性。 |
| `correct`、`honest` | 证明每个合法输入、每条随机分支都满足 `post`。 | `contract.honest` 推出指定的[诚实执行](../MpcUC/Upstream/Run.lean)存在返回值，且所有返回值都正确。无需模拟器。 |
| `plan`、`joint` | 由本方输入生成早期记录和等待本方输出的回调。证明 `contract.Matches real plan`，同时比较双方输出与两阶段视图的联合分布。 | 小规模可用下面的精确检查。大字长可仿照[份额刷新](examples/Refresh.lean)对均匀掩码作变量替换。 |
| `certified`、`operator`、`secure` | 保持理想功能、输入解码器和披露时序一致。 | `contract.certify joint` 和 `contract.operator certified` 给出可组合算子。`operator.realization` 得到分阶段 Frontier UC 的 `Realizes` 定理。 |

**务必人工核对模型。** `real` 是联合程序，可以读取整个请求。Lean 无法自行检查你是否遗漏了某一方的随机数、消息、分支或中间值。还要检查本方提交和理想输出是否已经编码了本应保密的信息。把 `post` 写成永真命题、把 `sample` 写成真实实现的副本，都可能让定理失去预期意义。

## 4. 证明失败时先找证据

将下面的代码放在独立文件中运行，或者直接运行 `lake env lean Demo.lean`。诊断结果包含双方输出和私有记录，请只用合成数据。

```lean
import MpcUC.Examples.PrivateAndFailures
open Examples.PrivateAnd

#eval contract.mismatch real plan false (true, false)
#eval contract.mismatch real badPlan false (true, false)
#eval ((real false (true, false)).mass witness,
       (contract.replay badPlan false (true, false)).mass witness)
```

第一项为 `none`。第二项给出一个具体事件，双方输出都是假，Alice 的输入为真，掩码为假，备选消息为 `(false, true)`。第三项显示此事件在真实协议中的概率为 `1/2`，在错误模拟器中为 `0`。该模拟器忘记把 Alice 的输入异或到第二条消息中。

检查自己的协议时，在副本顶部加上 `import MpcUC.Diagnostics`，在 `plan` 定义之后运行 `#eval contract.mismatch real plan false (true, false)`。把最后两个参数换成观察方和合法请求。单方输出、早期记录和完成记录需支持 `DecidableEq`，若要打印结果还需支持 `Repr`。

[精确检查器](../MpcUC/Diagnostics.lean)枚举两棵有限随机树的叶子，用有理数比较概率。`Contract.matches_iff` 证明，对**两方和所有合法请求**都得到 `none`，等价于该模拟器满足联合分布要求。可参考 `checked_joint`。检查单个输入只说明这一个输入。检查时间随叶子数呈平方增长，宽掩码应使用符号证明。

| 观察到的现象 | 可以得出的结论 | 已验证的例子 |
| --- | --- | --- |
| 找到输入和随机分支，重构值错误 | 当前实现不满足 `Correct`。检查选择位、符号、位宽和截断。 | `swapped_incorrect` |
| 重构正确，某份输出的概率不符 | 不能获得当前理想分布的证书。检查掩码采样。 | `fixed_rejected` |
| 输出分布一致，固定本方输入后改变另一方输入就能区分早期记录 | 用 `Contract.early_eq` 排除该规格下的任何 `Certified` 证书。 | `broadcast_rejected` |
| 只有候选模拟器的联合分布不匹配 | 当前 `plan` 失败。这个例子里换成正确的 `plan` 就能通过。 | `bad_plan_rejected` 和 `secure` |
| 策略失败、超时或目标未解 | 证明仍待完成。先缩小输入、检查定义，再寻找反例或补引理。 | 单凭报错无法判定协议不安全。 |

## 5. 把结论交给下一位使用者

在 `MyGate.lean` 末尾添加以下两行，再按第 2 步运行。检查定理陈述及其前提，核对传递依赖的公理。本项目只允许 `propext`、`Classical.choice`、`Quot.sound`。

```text
#print axioms MyGate.honest
#print axioms MyGate.secure
```

使用 `-DwarningAsError=true` 检查副本。仓库的 `./verify.sh` 只审计由 `MpcUC.lean` 导入的项目模块，不会自动审计根目录的副本。要纳入项目，请使用独立命名空间，将文件放进 `MpcUC/`，在 `MpcUC.lean` 中导入并运行 [`./verify.sh`](../verify.sh)。

交付时列出 `honest`、`secure`、输入域、允许披露、理想资源和未建模部分。定点协议还需单独证明[解码、范围与误差](../MpcUC/Upstream/Error.lean)。要在上层协议中复用，请先证明理想调用下的目标和调用次数上界，再用 [`Operator.compose`](../MpcUC/Upstream/Operators.lean)。具体 OT 实现、逐消息调度和源码一致性各有独立的证明义务。
