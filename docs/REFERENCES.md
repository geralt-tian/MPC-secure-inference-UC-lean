# Sources and attribution · 依赖与引用

For a reproducible citation, record this repository’s commit (`git rev-parse HEAD`), the full Lean declaration, its hypotheses and the relevant paper algorithm. Cite the upstream results used by that declaration separately. [Lake](../lakefile.toml) pins the two direct dependencies. The [manifest](../lake-manifest.json) records all resolved commits, including Mathlib. The [toolchain](../lean-toolchain) selects Lean 4.37.0-rc2.

For example, cite `Study.GEO.Lift.Upstream.replace_ot_sfe` together with GEO Algorithm 2, Frontier’s [multi-session theorem][multi] and [OT construction using SFE][sfe]. The conclusion covers replacement of the two OT calls.

本库使用 Lean 4.37.0-rc2，Lake 锁定了两个直接依赖及所有传递依赖。引用时请记录本仓库的提交号、Lean 定理全名、前提和对应的论文算法，并单独引用所用的上游成果。例如，引用 `Study.GEO.Lift.Upstream.replace_ot_sfe` 时，请同时指明 GEO 算法 2、Frontier 的多会话组合定理与 SFE 到 OT 的实现。该结论只涉及两个 OT 子程序的替换。

## Papers · 论文

- **SEAF** · Hao Guo, Zhaoqian Liu, Ximing Fu, Zhusen Liu. [SEAF: Secure Evaluation on Activation Functions with Dynamic Precision for Secure Two-Party Inference](https://www.usenix.org/conference/usenixsecurity25/presentation/guo-hao-seaf). 34th USENIX Security Symposium, 2025, pp. 3417–3435. [PDF](https://www.usenix.org/system/files/usenixsecurity25-guo-hao-seaf.pdf)
- **GEO** · Hao Guo, Zhaoqian Liu, Liqiang Peng, Shuaishuai Li, Ximing Fu, Weiran Liu, Lin Qu. [Efficient and High-Accuracy Secure Two-Party Protocols for a Class of Functions with Real-number Inputs](https://www.usenix.org/conference/usenixsecurity26/presentation/guo-hao). 35th USENIX Security Symposium, 2026, pp. 2903–2921. [PDF](https://www.usenix.org/system/files/usenixsecurity26-guo-hao.pdf)
- **CrypTen** · Brian Knott, Shobha Venkataraman, Awni Hannun, Shubho Sengupta, Mark Ibrahim, Laurens van der Maaten. [CrypTen: Secure Multi-Party Computation Meets Machine Learning](https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Paper.pdf). NeurIPS 2021. [Supplement, Appendix A and Algorithms 1–2](https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf) · [Table 3](https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=11) · [Algorithm variants](CRYPTEN.md) · [算法变体](CRYPTEN.zh-CN.md)

`GEO` is this repository’s short name for the second paper. The [proof index](PROOFS.md) distinguishes the printed algorithms from the variants formalized here.

本库用 `GEO` 简称第二篇论文。[证明索引](PROOFS.md) 区分论文原文与本库采用的变体。

## Source map · 源码与原作者

Links below point to the locked revisions. Names follow the authors listed in the corresponding Lean files. The right column identifies this project’s contribution.

以下链接固定到本库使用的提交，作者依据对应 Lean 文件头列出。右栏是本项目完成的工作。

| Upstream source · 上游源码 | Authors · 原作者 | Local result · 本库证明 |
| --- | --- | --- |
| CSLib [Scheme][scheme] · [PerfectlyPrivate][posterior] | Samuel Schlesinger | [Two-party additive sharing and posterior privacy](../MpcUC/Upstream/Sharing.lean) · 两方加法分享与后验隐私 |
| CSLib [PMF][pmf] | Josha Dekker, Devon Tuma, Kexing Ying, Samuel Schlesinger | [Finite coins generate uniform words](../MpcUC/Upstream/Distribution.lean) · 有限次公平抛币生成均匀随机比特向量 |
| CSLib [dist_bind_le][dist] | Samuel Schlesinger | [Zero distance after randomized output processing](../MpcUC/Upstream.lean) · 输出经随机后处理后统计距离仍为零 |
| CSLib [Synthesis][synth] · [Boolean.Synthesis][boolsynth] | Samuel Schlesinger | [Finite Boolean maps to multi-output circuits](../MpcUC/Upstream/Synthesis.lean) · 把有限布尔映射合成为多输出电路 |
| Frontier [CircuitEval][eval] · [BitString.Block][block] · [BitString.BitVec][bv] | Samuel Schlesinger | [Party inputs, bit order and masked outputs](../MpcUC/Upstream/GMW.lean) · 分块编码两方输入，按位转换并输出加法份额 |
| Frontier GMW2PC [Concrete][concrete] · [PassiveDefs][passive] | Phillipp Schoppmann | [GMW realization](../MpcUC/Upstream/GMW.lean) for [SEAF](../MpcUC/Upstream/SeafGMW.lean) and [GEO](../MpcUC/Upstream/GeoGMW.lean) · 两篇论文中定长映射的 GMW 实现证明 |
| Frontier [MPC.Basic][basic] · [SharedMul][mul] | Samuel Schlesinger (both), Karn Seth (SharedMul) | [SEAF shared AND](../MpcUC/Upstream/Mpc.lean) and [joint law](../MpcUC/Upstream/Composition.lean) · SEAF 共享与门及联合分布，假设理想 1-out-of-4 OT |
| Frontier [Emulation][emu] · [Composition][compose] · [MultiSession][multi] | Karn Seth | [Two OT substitutions in GEO Algorithm 2](../MpcUC/Upstream/UC.lean) · GEO 算法 2 的双 OT 替换 |
| Frontier [Execution][execution] · [KernelIntertwine][kernel] · [DummyAdversary][dummy] | Karn Seth | [Online state coupling and zero-error UC lift](../MpcUC/Upstream/Lifting.lean) · 在线状态耦合和零误差 UC 实现 |
| Frontier [HetMultiSession][family] | Karn Seth, Jonathan Katz | [Heterogeneous staged composition](../MpcUC/Upstream/Operators.lean) · 组合不同类型的算子与会话 |
| Frontier [PMF.Uniform][uniform] · [QueryCount.Support][support] | Josha Dekker, Devon Tuma, Kexing Ying, Samuel Schlesinger, Karn Seth, Renfei Zhou (Uniform) · Renfei Zhou (Support) | [Coin tree sampler](../MpcUC/Upstream/Sampling.lean) and [local shift mask laws](../MpcUC/Upstream/ShiftLeak.lean) · 抛币树采样与本地移位的掩码分布 |
| Frontier [ObliviousTransfer][ot] · [SFE][sfe] | Samuel Schlesinger, Phillipp Schoppmann | [Instantiation with ideal SFE](../MpcUC/Upstream/UC.lean) · 用理想 SFE 实例化 OT |
| Frontier [ReceiverAnd][and] · [QueryCount.Combinators][cost] | Samuel Schlesinger | [Receiver-only AND example and GEO gate call bound](../MpcUC/Upstream/UC.lean) · 接收方独享输出的与门示例与 GEO 调用次数上界 |
| Mathlib [exponential bounds][exp] · [real powers][pow] · [trigonometry][trig] | Mario Carneiro, Joseph Myers (bounds) · The mathlib Community (full lists in source) | [GEO identities over ℝ and cutoff error](../MpcUC/Upstream/Real.lean) · GEO 实数恒等式与区间截断误差 |

For Mathlib, use the [upstream BibTeX][bib] for The mathlib Community, [*The Lean Mathematical Library*](https://doi.org/10.1145/3372885.3373824), CPP 2020. Mathlib 的论文引用与 BibTeX 见上游说明。

This repository also defines the [local operator certificate](../MpcUC/Operator.lean), [interactive simulation](../MpcUC/Interactive.lean) and [case-study composition](../MpcUC/Papers.lean). The local passive model and Frontier’s UC model have separate definitions and proof obligations.

本项目还定义了本地算子证书、交互式模拟与两个案例的组合。本地被动安全模型和 Frontier 的 UC 模型各有独立的定义与证明义务。

## Staged UC realization · 分阶段 UC 实现

For `Study.SEAF.Staged.alg2`, cite SEAF Algorithm 2, [the online lift](../MpcUC/Upstream/Lifting.lean), Frontier's [state kernel][kernel] and [dummy-adversary theorem][dummy]. For [`Study.Papers.staged_compose`](../MpcUC/Upstream/Operators.lean), include both papers and the [heterogeneous family theorem][family]. State that this result concerns a server with atomic internal hybrid calls and one passive observation per session, with public decoder acceptance. See [the proof index](PROOFS.md#staged) for the exact disclosures.

引用 `Study.SEAF.Staged.alg2` 时请同时指明 SEAF 算法 2、本库的在线提升定理、Frontier 的状态核定理与虚拟对手定理。引用 `Study.Papers.staged_compose` 时请注明两篇论文和异构多会话组合定理。该模型把内部混合调用视为原子步骤，每个会话只开放一方的被动记录，解码是否成功公开。具体披露见[证明索引](PROOFS.md#staged)。

## GMW realization · GMW 实现证明的适用范围

[Frontier’s theorem][concrete] gives zero-error simulation for a fixed two-party circuit in its [statistical UC model][emu]. Each activation has a call budget, local computation is unbounded, and clients poll for outputs. Every static corruption set is covered under [passive behavior][passive]. The adversary may inspect corrupted views, schedule and abort. Party computations and the internal ideal bit OTs run honestly. The hardcoded OT router prevents replacing those OTs via `composeMulti` for a nonempty corruption set.

[上游定理][concrete] 在 [Frontier 的统计 UC 模型][emu] 中对固定两方电路给出零误差模拟。每次激活的调用次数受限，本地计算量不限，输出由调用方轮询获取。证明覆盖任意静态腐化集合，要求[被动行为][passive]。对手可观察被腐化方视图、调度或中止，双方的局部计算和内部理想比特 OT 均诚实执行。内部 OT 路由已固定，腐化集合非空时无法用 `composeMulti` 替换这些 OT。

In [GMW.lean](../MpcUC/Upstream/GMW.lean), `certify` uses this theorem for a synthesized circuit computing a masked reference function. Its mask contributions are explicit inputs. The separate `fresh` lemma requires one independent uniform contribution. `Secure.compose` replaces the **whole** ideal operator in a call-bounded outer protocol with an existing realization proof. The [SEAF](../MpcUC/Upstream/SeafGMW.lean) and [GEO](../MpcUC/Upstream/GeoGMW.lean) results apply to this circuit backend. The papers’ original message schedules and efficiency claims fall outside that proof.

本库的 `certify` 将该定理用于计算带掩码参考函数的合成电路。双方显式输入掩码贡献，另由 `fresh` 在其中一方贡献独立且均匀时证明份额分布。若外层协议满足调用次数上界且已有实现证明，`Secure.compose` 可将**整个**理想算子替换为 GMW 实现。SEAF 和 GEO 的这些结论限于电路后端，未涵盖论文原协议的消息时序与效率。

## Dependency licenses · 依赖许可证

Lake fetches the upstream packages separately. Each linked revision uses Apache-2.0. 这些许可证与声明对应 Lake 单独获取的上游依赖。

- [CSLib · 25276c4][cs] — [LICENSE][csl]
- [CSLib Frontier · 7c25159][fr] — [LICENSE][frl] · [NOTICE][notice]
- [Mathlib · 0c200c9][ml] — [LICENSE][mll]

[cs]: https://github.com/leanprover/cslib/tree/25276c4f91decbefca686493af028a1319b293a0
[csl]: https://github.com/leanprover/cslib/blob/25276c4f91decbefca686493af028a1319b293a0/LICENSE
[scheme]: https://github.com/leanprover/cslib/blob/25276c4f91decbefca686493af028a1319b293a0/Cslib/Crypto/Protocols/SecretSharing/Scheme.lean#L52
[posterior]: https://github.com/leanprover/cslib/blob/25276c4f91decbefca686493af028a1319b293a0/Cslib/Crypto/Protocols/SecretSharing/Defs.lean#L87-L101
[pmf]: https://github.com/leanprover/cslib/blob/25276c4f91decbefca686493af028a1319b293a0/Cslib/Probability/PMF.lean#L99
[dist]: https://github.com/leanprover/cslib/blob/25276c4f91decbefca686493af028a1319b293a0/Cslib/Probability/StatisticalDistance.lean#L130
[fr]: https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf
[frl]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/LICENSE
[notice]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/NOTICE
[basic]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/MPC/Basic.lean#L829
[mul]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/MPC/SharedMul.lean#L296
[emu]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Emulation.lean#L183-L224
[compose]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Composition.lean#L892
[multi]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/MultiSession.lean#L468
[ot]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean
[sfe]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/SFE.lean#L1934
[and]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Constructions/ReceiverAnd.lean#L216
[cost]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Languages/Probabilistic/Oracle/QueryCount/Combinators.lean
[ml]: https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc
[mll]: https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/LICENSE
[bib]: https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/CITATION.md
[exp]: https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/Mathlib/Analysis/Complex/ExponentialBounds.lean
[pow]: https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean
[trig]: https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean
[synth]: https://github.com/leanprover/cslib/blob/25276c4f91decbefca686493af028a1319b293a0/Cslib/Computability/Circuit/Synthesis.lean#L228-L235
[boolsynth]: https://github.com/leanprover/cslib/blob/25276c4f91decbefca686493af028a1319b293a0/Cslib/Computability/Circuit/Boolean/Synthesis.lean#L53-L99
[eval]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/MPC/CircuitEval.lean#L110-L115
[block]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/Data/BitString/Block.lean#L54-L75
[bv]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/Data/BitString/BitVec.lean#L44-L54
[concrete]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/Concrete.lean#L212-L231
[passive]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/PassiveDefs.lean#L20-L30
[execution]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Execution.lean#L729-L734
[kernel]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/KernelIntertwine.lean#L112-L122
[dummy]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/DummyAdversary.lean#L319-L324
[family]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/HetMultiSession.lean#L1352-L1364
[uniform]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Probability/PMF/Uniform.lean
[support]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Languages/Probabilistic/QueryCount/Support.lean
