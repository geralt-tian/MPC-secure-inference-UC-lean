# MPC-UC Lean

**Lean 4 proofs for secure two-party inference** · [简体中文](README.zh-CN.md) · [Proof index](docs/PROOFS.md) · [Sources and attribution](docs/REFERENCES.md)

MPC-UC Lean lets an operator author specify what two parties should compute, what each party may learn, and how much numerical error a caller must allow. An outer protocol can then reuse a proved operator through a composition theorem.

The first case studies are [SEAF](https://www.usenix.org/conference/usenixsecurity25/presentation/guo-hao-seaf) and [Efficient and High-Accuracy Secure Two-Party Protocols for a Class of Functions with Real-number Inputs](https://www.usenix.org/conference/usenixsecurity26/presentation/guo-hao), abbreviated **GEO** here.

**Private review build.** Each of the 13 algorithms has two Lean proofs in CSLib Frontier's UC model. One realizes the fixed-width reference function with passive GMW. The other realizes a [two-stage service](docs/PROOFS.md#staged) for the corresponding hybrid protocol, with zero distinguishing error. The latter permits one passive view per session and treats internal ideal calls as atomic. The original wire schedules and the accuracy of deployed tables need separate verification.

![SEAF and GEO share operator specifications for GMW UC, staged UC and numerical bounds](docs/architecture.svg)

## Reproduce the checks

Start with Git and [elan](https://github.com/leanprover/elan). Use an account with read access while the repository is private. From a source archive, start inside its extracted directory.

```sh
git clone https://github.com/geralt-tian/mpc-uc-lean.git
cd mpc-uc-lean
lake exe cache get
./verify.sh
```

The Mathlib cache step is optional. The first run needs network access and disk space for Lean and dependencies. Keep the checked-in [manifest](lake-manifest.json) for reproduction. Running `lake update` may change resolutions.

[verify.sh](verify.sh) builds the library, runs [Demo.lean](Demo.lean) and checks [Audit.lean](Audit.lean) with warnings treated as errors. The audit fails on an unimported project module or any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. It checks all 13 GMW and 13 staged UC theorems, two local-shift variants and negative tests. The [recorded check](checks.txt) covers 94 project modules. The theorem-constant count includes compiler-generated helpers.

### Read a result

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

Run `lake env lean Demo.lean` to evaluate small inputs. The example runs the word functions and a local scheduler. Circuit synthesis is an existence proof.

| Computation | Output | What it checks |
| --- | --- | --- |
| SEAF flags on 8-bit sums of (100, 155) and (100, 156) | `1`, `2` | The signed values −1 and 0 give packed bits 01 and 10. |
| GEO MW on 4-bit pairs (0, 0) and (1, 15) | `0`, `1` | Both encode zero. MW depends on the ordered shares. |
| ReLU with two mask contributions | `0`, `7` | The shares reconstruct the signed maximum with zero. |
| Interleaved [two-operator schedule](MpcUC/Example.lean) | `1 / 2` | The caller branches on an early observation and delivers in reverse order. |
| [Staged SEAF 2](Demo.lean) | `1` | Probability of hidden network events, a silent early poll and correct private outputs on the sample input. |

## What the proofs establish

### 1. A reusable UC reference implementation

[CSLib synthesis](MpcUC/Upstream/Synthesis.lean) gives a Boolean circuit for a finite word map. [Our GMW adapter](MpcUC/Upstream/GMW.lean) proves that the same circuit computes the masked implementation and the masked reference. It invokes [Frontier's passive GMW theorem][gmw] to obtain `UC.Realizes` for secure function evaluation, `fsfe (masked ref)`. The truth-table construction can require exponentially many gates. The theorem gives no practical gate count or communication estimate.

For a result of width *k*, each party appends a private contribution to its input. For contributions *r* and *s* the outputs are

```text
m  = (r + s) mod 2ᵏ
y₀ = m
y₁ = (ref(q) − m) mod 2ᵏ
```

Reconstruction holds for all contributions. Fix either contribution and sample the other uniformly and independently to get the ideal joint distribution of shares. The caller supplies randomness. The UC theorem by itself cannot ensure mask freshness. SEAF flags on this path form an additively shared packed word.

The [upstream model][emu] bounds oracle calls per activation and uses static corruption. The GMW construction enforces passive party steps with ideal OT, permits scheduling and abort, and fixes the internal OT sessions to honest operation. A caller may replace the **whole operator** using `Secure.compose` after proving the outer call bound and realization in the ideal hybrid. The theorem does not authorize replacing those internal OTs under corruption. There is no claimed equivalence with general computational UC.

### 2. Staged UC for the specialized protocols

[The server](MpcUC/Upstream/Staged.lean) accepts one private submission per party. The network may start a session, finish it or abort. A valid start chooses a party. Its early and late records are visible through this interface only if it is statically corrupted. Even when both parties are corrupted, this interface releases at most one record stream. Each party polls only its own output. The public accept/reject bit can depend on the joint input, for example the nonnegative-domain check in GEO 5.

[The lifting theorem](MpcUC/Upstream/Lifting.lean) extracts an online simulator from the operator certificate. It saves a continuation until the ideal late disclosure arrives. A state kernel then proves that every environment’s final output bit has the same distribution in the real execution with the dummy adversary and the ideal execution with the simulator. Frontier's dummy-adversary theorem gives `RealizesWithin` with zero error. The [sampler](MpcUC/Upstream/Sampling.lean) packs a finite coin tree into one uniform query. Call bounds do not bound the tape length or local work.

[Operator.compose](MpcUC/Upstream/Operators.lean) replaces a fixed family of independently addressed sessions with different types. The caller supplies its call bound and a realization proof using the ideal services. [Run.lean](MpcUC/Upstream/Run.lean) separately proves correctness of the actual no-abort client, including a premature poll. An adversarial scheduler can prevent completion.

**Two boundaries matter for reuse.**

- **GEO 2.** [Two separately scheduled word OTs](MpcUC/Upstream/Comparison.lean) give the same joint distribution of both outputs and a single-party view on the checked honest schedule with valid inputs. The view is projected from the final OT records for analysis. On another schedule the sender can poll before the receiver submits. Against an ideal service that waits, [the distinguishing advantage is 1](MpcUC/Upstream/RawGate.lean). This detects delivery timing.
- **GEO 4 and 6.** Exact truncation uses the ordinary local input and output disclosures. For local shifts, [the ideal service](MpcUC/Upstream/ShiftLeak.lean) additionally supplies the discarded bits of each of the three local row shares at start. [Two zero-input counterexamples](MpcUC/Upstream/ShiftPrivacy.lean) show why the output share alone can fail to simulate the correlation with both caller outputs under fresh masks. They do not establish plaintext recovery.

Other results use the following models.

| Model | Checked examples | Scope |
| --- | --- | --- |
| [Frontier MPC](MpcUC/Upstream/Composition.lean) | SEAF 2, `seaf_joint` | Both outputs and one party's comparison and OT views have the simulated joint law. Assumes ideal comparison/equality and 1-out-of-4 OT. |
| [Frontier UC](MpcUC/Upstream/UC.lean) | GEO 2, `replace_ot_sfe`, `honest_correct` | Substitute the two word OTs inside the same gate and verify reconstruction on a fixed schedule. |
| [Local perfect simulation](MpcUC/Operator.lean) | [SEAF 2 plus GEO 1](MpcUC/Papers.lean), `Papers.extend` | Simulate either fixed passive observer for all finite-path adaptive callers. A caller can submit both shares and receive both outputs. The simulator sees the specified disclosures at each stage. |
| [Local interactive machines](MpcUC/Interactive.lean) | SEAF 2 plus GEO 2, `Papers.messages` | Interleave individual ideal calls by session. SEAF here uses two opposite binary OTs. OT internals stay atomic. |

The local quantifier order is **for every observer, there exists one simulator for all environments**. [Context substitution](MpcUC/Context.lean) includes private caller state. Ideal calls with fresh masked replies are assumptions until a separate implementation proof discharges them. The lift applies to the specified server interface. A standalone trace equality cannot justify changing the network schedule.

### 3. Functional and numerical correctness

| Paper | Covered operations | Assumptions that matter |
| --- | --- | --- |
| [SEAF 1–4](MpcUC/Upstream/SeafGMW.lean) | Single interval, DReLU and −1, category 2 and 3 tests | Signed endpoints, exact truncation, a representable public window. |
| [SEAF 5–7](MpcUC/SeafCombined.lean) | Dynamic precision, piecewise affine evaluation, branch selection and parity | [Optimization](MpcUC/SeafPrecision.lean) ranges over a supplied finite list and integer grid. A successful fit yields ε+1 units on that grid with representability. Combined circuits fix a public rounding bit. Outer branches and folding need separate error bounds. |
| [GEO 1–3](MpcUC/Upstream/GeoGMW.lean) | Three MW branches, conversion and signed floor division | Ordered shares, signed range, divisibility for conversion, positive divisor and enough remainder bits. Guarded circuits return zero outside their domain. |
| [GEO 4–6](MpcUC/GeoTables.lean) | Power, reduced exponential and sine | [Real identities](MpcUC/Upstream/Real.lean) and encoded tables are distinct. Exact and shifted versions have distinct staged certificates. Fixed-tape circuit proofs retain the low-bit carry. |

[The table bounds](MpcUC/Upstream/TableAccuracy.lean) propagate errors from three power factors or six sine factors to the reconstructed result. Let *E* be the resulting factor error budget in output ULP. Under the signed range conditions, exact flooring gives error below *E* + 1 and local shifts below *E* + 2 for every row mask. Sine also checks the grouped sums and difference for overflow. The range-reduced exponential can use the exact-floor power table directly.

**Review the boundary cases.** The printed SEAF 6 selector gives 1 for the ELU example at zero. [The checked variant](MpcUC/SeafSelectors.lean) uses the left branch from Eq. (4) and gives 0. [GEO 1](MpcUC/GeoCompare.lean) avoids an unrepresentable sentinel and allocates enough bits for the largest quotient. [GEO 5](MpcUC/GeoRangeArithmetic.lean) subtracts one encoded unit in the DReLU test to implement a strict cutoff.

At *x* = 8, *f* = 12, width 17, the corrected zero branch has error strictly between 1.37 and 1.375 output units against the exact exponential. Rounding the reference to the nearest millionth gives **1.37216 ULP**. This checks the cutoff only. [The retained-branch bound](MpcUC/Upstream/Error.lean) propagates supplied lookup and coefficient errors through the shift and floor operation, also for the [reconstructed circuit output](MpcUC/Upstream/GeoAccuracy.lean). It does not reproduce the paper's measured maximum.

## Add an operator

Start with the [complete ReLU example](MpcUC/Examples/Relu.lean). It proves the signed maximum, obtains a UC certificate for every word width and rejects an unsigned implementation on −1.

1. Define the ideal word function independently. Document the input encoding, signed range, overflow, out-of-domain result and output sharing.
2. Implement the word map and prove pointwise equality. Apply `Study.Upstream.GMW.certify` to obtain the reference realization. For approximate functions also prove an explicit bound against a named reference.
3. For a staged implementation, specify the ideal resources and each observable event. Check [the private input decoder](MpcUC/Upstream/Decoders.lean), [the disclosure schedule](MpcUC/Operator.lean) and a simulation for each party. Package the decoder and certificate using `bundle`. This yields a realization, honest execution correctness and composition with other operators.
4. Import the module through [MpcUC.lean](MpcUC.lean), add a negative test and run `./verify.sh`. Record the actual model and remaining assumptions in the [proof index](docs/PROOFS.md).

The following example in [Demo.lean](Demo.lean) uses SEAF 2. A new operator supplies its own decoder and certificate.

```lean
import MpcUC
open Study PortUC.Bridge.Staged

def flags := bundle SEAF.Request.inputs SEAF.OT.accepted

example : Cslib.Crypto.Protocols.UC.Realizes flags.protocol flags.ideal :=
  flags.realization

#check Operator.run_correct
#check Operator.compose
```

## Dependencies and citation

[Lean 4.37.0-rc2](lean-toolchain) · [CSLib `25276c4`][cs] · [CSLib Frontier `7c25159`][fr] · [Mathlib `0c200c9`][ml]

CSLib supplies secret-sharing definitions, probability and circuit synthesis. Frontier supplies MPC, GMW and UC theorems. Mathlib supplies the real analysis. The [source map](docs/REFERENCES.md) credits the original authors, links the exact declarations and Apache-2.0 notices, and gives citations for both papers. Cite the relevant paper, upstream result and this repository's commit together.

## Roadmap

- **Close the paper-specific gaps.** Refine the atomic calls to independently scheduled messages with matching delivery rules. Verify deployed coefficient tables and propagate error through all truncations. Relate code-level traces to the Lean programs.
- **Build a shared operator library.** Cover arithmetic and Boolean sharing, A2B/B2A, comparison, truncation, lookup, multiplication, matrix products, convolution and pooling. Track communication and rounds separately from correctness.
- **Compose larger inference workloads.** Add GELU, sigmoid, tanh, reciprocal, inverse square root, softmax, normalization and attention. Propagate scale, range and error across layers.
- **Extend the security models.** Formalize preprocessing and reuse conditions, compare OT, VOLE and triple-based implementations, and distinguish passive, malicious, multiparty and computational guarantees. Each extension needs its own assumptions and composition theorem.

[cs]: https://github.com/leanprover/cslib/tree/25276c4f91decbefca686493af028a1319b293a0
[fr]: https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf
[ml]: https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc
[gmw]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Constructions/GMW2PC/Concrete.lean#L223-L231
[emu]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Crypto/Protocols/UC/Emulation.lean#L183-L224
