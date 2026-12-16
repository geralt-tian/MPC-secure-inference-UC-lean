# CrypTen · From secret shares to a ReLU neuron

[简体中文](CRYPTEN.zh-CN.md) · [Framework](../README.md) · [Proof index](PROOFS.md) · [Findings and model changes](FINDINGS.md#crypten) · [Lean entry point](../MpcUC/CrypTen.lean)

**What is verified?** For any length `n`, two parties hold additive shares of both an input vector and a weight vector. They compute a private dot product and a single ReLU output without bias. Lean proves staged UC realization and a separate numerical statement for each of two ways of connecting them. The result stays shared.

This is an algorithm study of [Knott et al., NeurIPS 2021][paper]. The [supplement][sup] defines the protocols. [Table 3][table] supplies the operator names below. We specialize to two parties, choose a 64-bit prefix circuit and specify disclosure times and rounding. No correspondence to any software release is claimed.

## Follow the proof

```mermaid
flowchart LR
    X["Shared inputs and weights"] --> D["Private dot product"]
    D -->|raw| A["64-bit A2B"]
    D --> T["Local signed division"]
    T --> A
    A --> S["Extract XOR sign shares"]
    S --> B["One-bit B2A"]
    B --> M["Multiply by 1 minus sign bit"]
    D -->|raw value| M
    T -->|scaled value| M
    M --> Y["Fresh ReLU shares"]
```

Use the same branch for the sign test and the value being masked. Each multiplication in the diagram has fresh ideal preprocessing. The final selector has scale one.

| [Layer](../MpcUC/CrypTen/Layer.lean) | What the ideal simulator learns | Correctness for the honest schedule |
| --- | --- | --- |
| `Layer.secure n` | Local vector shares at start, final local share at completion | `Layer.honest` gives ring semantics. With `Fits`, `Layer.signed` gives the exact signed ReLU of the integer dot product. |
| `Layer.Scaled.secure d n` | Also the local raw dot-product share at start | `Layer.Scaled.honest` describes possible rounded outputs. [`distribution` and `error_probability`](../MpcUC/CrypTen/Accuracy.lean) give the output law and a tail bound. |

Let `S` be the exact sum of products of reconstructed signed integers. `Fits` means $-2^{63} \le S < 2^{63}$. For representable positive public divisor $d$, each party divides its own signed raw share towards zero. If $Y$ is the reconstructed signed output of this **scaled** algorithm, Lean proves

$$
\Pr\left[\left|Y-\max(0,S/d)\right|\ge 2\right]\le \frac{|S+1|}{2^{64}}.
$$

The threshold is two integer output units, before any further decoding. For a raw dot product of 65535 the bound is $2^{-48}$. At the upper end of the signed range it reaches $1/2$. It bounds numerical error, independently of the UC statement. It excludes quantization of the original inputs.

The [signed wrap probability](../MpcUC/CrypTen/SignedWrap.lean) for a uniform split `(m, S − m)` is exactly the right-hand side. The `+1` comes from the asymmetric two’s-complement interval. On a split without wrap, `safe_round` bounds the error strictly below two. A wrap need not cause failure. The proof averages over the actual output distribution without assuming that all sampled shares avoid wrap.

## Operator map

**UC** means a staged realization and reconstruction result for the specified algorithm. **Identity** marks an arithmetic fact. **Schema** proves a parameterized algorithm, leaving the named tensor operation’s index map to the caller. The table omits the namespace `CrypTen`. A raw product is modulo $2^w$, before rescaling.

| Operation | Algorithm and conditions | Lean evidence |
| --- | --- | --- |
| [`add`, `sub`, `neg`, `mul`](../MpcUC/CrypTen/Arithmetic.lean) | UC · 64-bit local arithmetic, integer public scaling. Only party zero adds a public offset. Shares stay deterministic. | `Local.secure`, `affine_eq`, `add_eq`, `subtract_eq`, `neg_eq`, `scale_eq` |
| [`sum`, `cumsum`, `trace`](../MpcUC/CrypTen/Reduction.lean) | UC · one axis, inclusive prefixes and a square matrix diagonal. Common scale. | `Reduction.sum_secure`, `Reduction.cumsum_honest`, `Reduction.trace_correct` |
| [`mul`](../MpcUC/CrypTen/Beaver.lean) | UC · private scalar multiplication. Open both masked differences together, add the public cross term once. | `Beaver.reconstruct`, `Beaver.secure` |
| [`square`](../MpcUC/CrypTen/Square.lean) | UC · one fresh pair sharing a random word and its square, one masked opening. | `Square.reconstruct`, `Square.secure` |
| [`dot`, `matmul`](../MpcUC/CrypTen/Bilinear.lean) | UC · private operands, public dimensions. One bilinear triple covers the entire result, preserving correlations across entries. | `Bilinear.Map.joint`, `Bilinear.dot_secure`, `Bilinear.matmul_secure` |
| [`ger`](../MpcUC/CrypTen/Outer.lean) | UC · two private vectors to an outer-product matrix. | `Bilinear.ger_correct`, `Bilinear.ger_secure` |
| [`conv1d`, `conv2d`](../MpcUC/CrypTen/Convolution.lean) | UC · secret filter, single-channel valid cross-correlation, unit stride and dilation, no bias. | `Convolution.conv1d_secure`, `Convolution.conv2d_correct`, `Convolution.conv2d_secure` |
| [`xor`, `shift`, `and`](../MpcUC/CrypTen/Binary.lean) | Identity for XOR and logical right shift. UC for packed Beaver AND. | `Binary.xor_correct`, `Binary.shift_correct`, `Binary.secure` |
| [`A2B`](../MpcUC/CrypTen/SPKBeaver.lean) | UC · 64-bit arithmetic to XOR sharing via six prefix levels and 13 packed private AND calls, retaining the local records. | `SPKBeaver.count`, `SPKBeaver.gate_law`, `SPKBeaver.secure` |
| [`B2A`](../MpcUC/CrypTen/B2A.lean) | UC · Algorithm 2 converts one shared bit with a fresh correlated bit and a masked XOR opening. | `B2A.reconstruct`, `B2A.secure` |
| [`ltz`, `lt`](../MpcUC/CrypTen/Compare.lean) | UC · extract the sign bit. Signed less-than requires that the subtraction does not overflow. | `LTZ.honest`, `Compare.signed`, `Compare.secure` |
| [`ge`, `le`, `gt`, `eq`](../MpcUC/CrypTen/Logic.lean) | Identities for derived comparisons with range hypotheses for the differences used. | `Logic.comparisons`, `Logic.equality_formula` |
| [`where`](../MpcUC/CrypTen/Mux.lean) | UC · a one-product variant `y + b(x−y)`. The reconstructed arithmetic selector must be 0 or 1 for Boolean selection. | `Mux.secure`, `Mux.select` |
| [`min`, `max`](../MpcUC/CrypTen/Mux.lean) | UC · compare and select between two values, under the subtraction condition. Returns only the value. | `Extremum.secure`, `Extremum.signed` |
| [`relu`, `abs`](../MpcUC/CrypTen/Activation.lean) | UC · signed ReLU on all words via the nonnegative selector. Signed absolute value excludes the minimum integer. | `Activation.secure`, `Activation.relu_signed_output`, `Activation.relu_decoded`, `Activation.abs_signed` |
| [`wrap`](../MpcUC/CrypTen/Wrap.lean) | UC · Algorithm 1 counts unsigned wraps with a fresh mask, shares of its carry and ideal comparison. | `Wrap.reconstruct_nat`, `Wrap.secure`, `Wrap.skip_probability` |
| [`div`](../MpcUC/CrypTen/Rescale.lean) | UC · public positive divisor, signed local division towards zero. The ideal output depends on both input shares. | `Rescale.secure`, `Rescale.error_lt_two`, `Rescale.wrap_identity` |
| [`gather`, `index_select`, `narrow`, `take`, `t`, `transpose`, `pad`](../MpcUC/CrypTen/Layout.lean) | Schema · UC for a public read map or public padding. Includes an explicit transpose identity. | `Layout.secure`, `Layout.gather_eq`, `Layout.transpose_eq` |
| [`clone`, `cat`, `flatten`, `flip`, `permute`, `reshape`, `view`, `roll`, `squeeze`, `stack`, `unsqueeze`](../MpcUC/CrypTen/Layout.lean) | Schema · supply a public map from output positions to input positions. Repeated reads keep identical local shares. | `Layout.honest`, `Layout.repeated` |

## Three checks before composition

1. **Which sign test?** The [strict selector][act] gives `x · [x > 0]`. Implementing the test by the sign of `0 − x` fails at $-2^{63}$, as [`Logic.min_counterexample`](../MpcUC/CrypTen/Logic.lean) shows. `Activation.strict_signed` excludes that word. The layer uses `x · (1 − [x < 0])`. It gives the same mathematical ReLU even at zero, without a negation overflow. Its [prefix adder](../MpcUC/CrypTen/SPK.lean) has an [ideal AND version](../MpcUC/CrypTen/SPKShares.lean) and a version with binary Beaver records. The number of gates does not measure communication rounds.
2. **What does rounding depend on?** Both `(1,1)` and `(2,0)` reconstruct 2. Dividing each share by 2 yields reconstructed values 0 and 1. [`Rescale.no_plain_certificate`](../MpcUC/CrypTen/Rescale.lean) excludes any certificate for that 8-bit routine whose reconstructed ideal law depends only on the clear input, even on nonwrapping splits. `wrap_sign_flip` gives a 64-bit example where local division changes the sign. Separately, dropping the ideal comparison in [Algorithm 1][wrap] yields an **unsigned count** error with probability `x.toNat / 2^w` under a uniform mask. This differs from the signed error bound above.
3. **When does the view arrive?** [`Sequential.joint`](../MpcUC/Sequential.lean) requires a locally simulatable intermediate share and the same ideal output law for every valid intermediate pair. The subcall records arrive together at completion. For the scaled layer, [`boundary_certified`](../MpcUC/Boundary.lean) instead allows the local raw share at start. The observer’s early record includes the first stage transcript and the local quotient. [`Beaver.Timing.early_rejected`](../MpcUC/CrypTen/BeaverTiming.lean) rules out the same late-output certificate when the local triple and outgoing contributions arrive early, even though the output law is unchanged. This rejects a particular timing specification.

The [staged UC model](../README.md#security-model-and-limits) uses a joint server, static passive observation of at most one selected party, bounded oracle calls and atomic internal calls. A joint-law proof includes both output shares and the selected view. Ideal preprocessing, ideal calls named above and the chosen delivery schedule are assumptions. The results do not establish malicious security, arbitrary message scheduling, or end-to-end security of a whole network.

## Remaining obligations

| Operators | What still needs a proof |
| --- | --- |
| `scatter` | Specify the public write map and collisions. |
| `sign`, `ge`, `le`, `gt`, `eq`, `B2A` | Package the standalone sign and derived comparisons with their full output laws. Combine all bits for a full-word B2A. |
| `relu6`, `hardtanh`, `prod` | Compose clipping and repeated multiplication, including all rescaling steps. |
| `argmax`, `argmin`, `max`, `min`, `max_pool2d` | Prove the vector reduction, tie policy and optional index output. |
| `mean`, `avg_pool2d`, `div` | Combine sum and division. A private divisor also requires a reciprocal and a domain condition. |
| `exp`, `log`, `reciprocal`, `sqrt`, `pow`, `pos_pow`, `cos`, `sin`, `erf` | Fix the approximation, iteration count and input interval, then bound the decoded error. |
| `sigmoid`, `tanh`, `softmax`, `log_softmax` | Combine approximations and reductions with bounds on the denominator and range. |
| `norm`, `var`, `batchnorm` | Track moments, variance, stabilizing constants and inverse square root. |
| `binary_cross_entropy`, `cross_entropy`, `dropout` | Specify valid probability ranges and the visibility and law of the random mask. |

## Reproduce the claims

```sh
lake build MpcUC.CrypTen
./verify.sh
```

```lean
import MpcUC.CrypTen
open CrypTen

#check Bilinear.matmul_secure 64 8 16 4
#check SPKBeaver.count
#check relu_secure
#check Activation.relu_signed_output (a := binaryBeaver)
#check Extremum.secure binaryBeaver .upper
#check Layer.secure 128
#check Layer.signed
#check Layer.Scaled.secure
#check Layer.Scaled.error_probability
```

[Examples](../Demo.lean) check matrix multiplication, convolution, selection and boundary cases on fixed tapes. The [axiom audit](../Audit.lean) covers every imported project declaration.

[paper]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Paper.pdf#page=5
[sup]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf
[table]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=11
[act]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=4
[wrap]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=2
