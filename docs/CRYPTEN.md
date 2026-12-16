# CrypTen · From secret shares to a ReLU neuron

[简体中文](CRYPTEN.zh-CN.md) · [Framework](../README.md) · [Proof index](PROOFS.md) · [Findings and model changes](FINDINGS.md#crypten) · [Lean entry point](../MpcUC/CrypTen.lean)

**What is verified?** For any length `n`, two parties hold additive shares of both an input vector and a weight vector. They compute a private dot product and a single ReLU output without bias. Lean proves staged UC realization and a separate numerical statement for each of three ways of connecting them. The result stays shared.

This is an algorithm study of [Knott et al., NeurIPS 2021][paper]. The [supplement][sup] defines the protocols. [Table 3][table] supplies the operator names below. We specialize to two parties, choose a 64-bit prefix circuit and specify disclosure times and rounding. No correspondence to any software release is claimed.

## Follow the proof

```mermaid
flowchart LR
    X["Shared inputs and weights"] --> D["Private dot product"]
    D -->|raw| R["ReLU"]
    D --> L["Divide each share toward zero"] --> R
    D --> A["A2B"] --> H["Signed shift on XOR shares"] --> B["Whole-word B2A"] --> R
    R --> Y["Fresh output shares"]
```

Choose one path. ReLU converts its input to binary shares, converts the sign bit back to arithmetic shares, and multiplies the input by one minus that bit. Each private gate uses independent fresh ideal preprocessing.

| [Layer](../MpcUC/CrypTen/Layer.lean) | What the ideal simulator learns | Correctness for the honest schedule |
| --- | --- | --- |
| `Layer.secure n` | Local vector shares at start, final local share at completion | `Layer.honest` gives ring semantics. With `Fits`, `Layer.signed` gives the exact signed ReLU of the integer dot product. |
| `Layer.Scaled.secure d n` | Also the local raw dot-product share at start | `Layer.Scaled.honest` describes possible rounded outputs. [`distribution` and `error_probability`](../MpcUC/CrypTen/Accuracy.lean) give the output law and a tail bound. |
| [`Layer.Floor.secure s n`](../MpcUC/CrypTen/FixedProduct.lean) | Only the original local input and final local output share | `signed` and `decoded` prove exact flooring and a decoded error bound under `Fits`. |

Let `S` be the exact sum of products of reconstructed signed integers. `Fits` means $-2^{63} \le S < 2^{63}$. For representable positive public divisor $d$, each party divides its own signed raw share towards zero. If $Y$ is the reconstructed signed output of this **local division** algorithm, Lean proves

$$
\Pr\left[\left|Y-\max(0,S/d)\right|\ge 2\right]\le \frac{|S+1|}{2^{64}}.
$$

The threshold is two integer output units, before any further decoding. For a raw dot product of 65535 the bound is $2^{-48}$. At the upper end of the signed range it reaches $1/2$. It bounds numerical error, independently of the UC statement. It excludes quantization of the original inputs.

The [signed wrap probability](../MpcUC/CrypTen/SignedWrap.lean) for a uniform split `(m, S − m)` is exactly the right-hand side. The `+1` comes from the asymmetric two’s-complement interval. On a split without wrap, `safe_round` bounds the error strictly below two. A wrap need not cause failure. The proof averages over the actual output distribution without assuming that all sampled shares avoid wrap.

### Exact floor via conversion

[`ViaBinary.floor`](../MpcUC/CrypTen/ViaBinary.lean) applies A2B, a signed right shift by `s` on each XOR share, and whole-word B2A. For every additive split it reconstructs the signed floor after division by $2^s$. For example, `−3` divided by 2 gives `−2`. This library variant needs extra conversions and preprocessing. Its rounding rule differs from division towards zero.

For inputs and weights encoded at scale $2^s$, if the exact integer dot product `S` fits in signed 64 bits, the final signed output `Y` satisfies

$$
Y = \max(0,\lfloor S/2^s\rfloor),\qquad
\left|Y/2^s-\max(0,S/2^{2s})\right| < 2^{-s}.
$$

This bound holds for every honest result. It compares against the encoded inputs and rescales once after the dot product. For stepwise `prod`, [association matters](FINDINGS.md#ct-10).

## Operator map

**UC** means a staged realization and reconstruction result for the specified algorithm. **Schema** proves a parameterized algorithm, leaving the named tensor operation’s index map to the caller. The table omits the namespace `CrypTen`. A raw product is modulo $2^w$, before rescaling.

| Operation | Algorithm and conditions | Lean evidence |
| --- | --- | --- |
| [`add`, `sub`, `neg`, `mul`](../MpcUC/CrypTen/Arithmetic.lean) | UC · 64-bit local arithmetic, integer public scaling. Only party zero adds a public offset. Shares stay deterministic. | `Local.secure`, `affine_eq`, `add_eq`, `subtract_eq`, `neg_eq`, `scale_eq` |
| [`sum`, `cumsum`, `trace`](../MpcUC/CrypTen/Reduction.lean) | UC · one axis, inclusive prefixes and a square matrix diagonal. Common scale. | `Reduction.sum_secure`, `Reduction.cumsum_honest`, `Reduction.trace_correct` |
| [`mul`](../MpcUC/CrypTen/Beaver.lean) | UC · private scalar multiplication. Open both masked differences together, add the public cross term once. | `Beaver.reconstruct`, `Beaver.secure` |
| [`square`](../MpcUC/CrypTen/Square.lean) | UC · one fresh pair sharing a random word and its square, one masked opening. | `Square.reconstruct`, `Square.secure` |
| [`dot`, `matmul`](../MpcUC/CrypTen/Bilinear.lean) | UC · private operands, public dimensions. One bilinear triple covers the entire result, preserving correlations across entries. | `Bilinear.Map.joint`, `Bilinear.dot_secure`, `Bilinear.matmul_secure` |
| [`ger`](../MpcUC/CrypTen/Outer.lean) | UC · two private vectors to an outer-product matrix. | `Bilinear.ger_correct`, `Bilinear.ger_secure` |
| [`conv1d`, `conv2d`](../MpcUC/CrypTen/Convolution.lean) | UC · secret filter, single-channel valid cross-correlation, unit stride and dilation, no bias. | `Convolution.conv1d_secure`, `Convolution.conv2d_correct`, `Convolution.conv2d_secure` |
| [`xor`, `not`, `shift`, `mask`](../MpcUC/CrypTen/LocalBinary.lean) | UC · XOR, NOT, public AND/OR/XOR masks, logical shifts and arithmetic right shift for any width. The output shares are deterministic. | `LocalBinary.xor_secure`, `LocalBinary.honest`, `LocalBinary.secure`, `LocalBinary.no_refresh` |
| [`and`](../MpcUC/CrypTen/Binary.lean) | UC · packed private AND over XOR shares with an independent binary Beaver triple. | `Binary.reconstruct`, `Binary.secure` |
| [`A2B`](../MpcUC/CrypTen/SPKBeaver.lean) | UC · 64-bit arithmetic to XOR sharing via six prefix levels and 13 packed private AND calls, retaining the local records. | `SPKBeaver.count`, `SPKBeaver.gate_law`, `SPKBeaver.secure` |
| [`B2A`](../MpcUC/CrypTen/B2A.lean) | UC · Algorithm 2 converts one shared bit with a fresh correlated bit and a masked XOR opening. | `B2A.reconstruct`, `B2A.secure` |
| [`B2A`](../MpcUC/CrypTen/WordB2A.lean) | UC · whole words at any width. Each bit uses its own correlated bit. Weights start at 1. The output is a fresh additive split. | `WordB2A.reconstruct`, `WordB2A.honest`, `WordB2A.secure` |
| [`A2B→B2A`, `B2A→A2B`](../MpcUC/CrypTen/RoundTrip.lean) | UC · 64-bit round trips preserve the word and refresh shares. The observer’s intermediate share is independent of the final pair for fixed input shares. | `RoundTrip.Additive.secure`, `RoundTrip.Xor.secure`, `RoundTrip.Additive.intermediate`, `RoundTrip.Xor.intermediate` |
| [`ltz`, `lt`](../MpcUC/CrypTen/Compare.lean) | UC · extract the sign bit. Signed less-than requires that the subtraction does not overflow. | `LTZ.honest`, `Compare.signed`, `Compare.secure` |
| [`gt`, `ge`, `le`, `eq`, `ne`](../MpcUC/CrypTen/Relations.lean) | UC · paper formulas in the word ring. `signed_iff` characterizes precisely when the result encodes the intended Boolean. | `Relations.secure`, `Relations.signed_iff`, `Relations.pair_failure` |
| [`lt`, `gt`, `ge`, `le`](../MpcUC/CrypTen/TotalOrder.lean) | UC · full-range signed variant. Use the first sign when signs differ, otherwise the difference sign. Three A2Bs, one packed AND and one single-bit B2A. | `TotalOrder.lt_correct`, `TotalOrder.honest`, `TotalOrder.secure` |
| [`eq`, `ne`](../MpcUC/CrypTen/TotalEquality.lean) | UC · full-range variant via the ring magnitude of the modular difference. No signed range restriction. | `TotalEquality.signed`, `TotalEquality.secure`, `TotalEquality.agreement_iff` |
| [`sign`](../MpcUC/CrypTen/Sign.lean) | UC · `2[x>0]−1` returns −1 at zero. The strict version excludes the minimum, the variant using ReLU covers every word. Refresh is optional. | `Sign.secure`, `Sign.total_signed`, `Sign.distribution`, `Sign.Refreshed.secure` |
| [`where`](../MpcUC/CrypTen/Mux.lean) | UC · a one-product variant `y + b(x−y)`. The reconstructed arithmetic selector must be 0 or 1 for Boolean selection. | `Mux.secure`, `Mux.select` |
| [`min`, `max`](../MpcUC/CrypTen/Mux.lean) | UC · compare and select between two values, under the subtraction condition. Returns only the value. | `Extremum.secure`, `Extremum.signed` |
| [`relu`, `abs`](../MpcUC/CrypTen/Activation.lean) | UC · signed ReLU on all words via the nonnegative selector. Signed absolute value excludes the minimum integer. | `Activation.secure`, `Activation.relu_signed_output`, `Activation.relu_decoded`, `Activation.abs_signed` |
| [`min`, `max`, `clamp`, `relu6`, `hardtanh`](../MpcUC/CrypTen/Clamp.lean) | UC · full-range two-value extrema, public clipping. For exact decoding at positive integer scale `s`, require `6s < 2^63` for ReLU6 and `s < 2^63` for Hardtanh. | `TotalExtremum.secure`, `Clamp.secure`, `Clamp.relu6_decoded`, `Clamp.hardtanh_decoded` |
| [`wrap`](../MpcUC/CrypTen/Wrap.lean) | UC · Algorithm 1 counts unsigned wraps with a fresh mask, shares of its carry and ideal comparison. | `Wrap.reconstruct_nat`, `Wrap.secure`, `Wrap.skip_probability` |
| [`div`](../MpcUC/CrypTen/Rescale.lean) | UC · public positive divisor, signed local division towards zero. The ideal output depends on both input shares. | `Rescale.secure`, `Rescale.error_lt_two`, `Rescale.wrap_identity` |
| [`A2B→shift→B2A`](../MpcUC/CrypTen/ViaBinary.lean) | UC · lift a local XOR-share map to arithmetic shares. Arithmetic right shift implements signed floor for any public shift. | `ViaBinary.secure`, `ViaBinary.floor`, `ViaBinary.rounding_example` |
| [`mul`, `square`, `dot`](../MpcUC/CrypTen/FixedProduct.lean) | UC · rescale a raw ring product once. A signed 64-bit fit of the exact product or total dot gives a decoded error below one output unit. | `FixedProduct.secure`, `FixedProduct.signed`, `FixedProduct.decoded` |
| [`prod`](../MpcUC/CrypTen/Product.lean) | UC · nonempty public index list. Raw ring product or left fold with a prescribed floor after each ring multiplication. | `Product.raw_secure`, `Product.raw_honest`, `Product.fixed_secure`, `Product.fixed_honest` |
| [`max`, `min`, `max_pool2d`](../MpcUC/CrypTen/Extrema.lean) | UC · value of one nonempty public window, including repeated indices. The output is an input value that dominates all the others in signed order. | `Extrema.secure`, `Extrema.max_signed`, `Extrema.min_signed` |
| [`gather`, `index_select`, `narrow`, `take`, `t`, `transpose`, `pad`](../MpcUC/CrypTen/Layout.lean) | Schema · UC for a public read map or public padding. Includes an explicit transpose identity. | `Layout.secure`, `Layout.gather_eq`, `Layout.transpose_eq` |
| [`clone`, `cat`, `flatten`, `flip`, `permute`, `reshape`, `view`, `roll`, `squeeze`, `stack`, `unsqueeze`](../MpcUC/CrypTen/Layout.lean) | Schema · supply a public map from output positions to input positions. Repeated reads keep identical local shares. | `Layout.honest`, `Layout.repeated` |
| [`scatter`, `scatter_add`](../MpcUC/CrypTen/Scatter.lean) | UC · public map and source order. One variant uses the last writer, another sums all updates into each destination. Unwritten positions are unchanged. | `Scatter.secure`, `Scatter.honest`, `Scatter.winner_agreement` |

## Choosing primitives

- **Comparisons.** Use `Compare` and `Relations` when the required differences fit. The precise exceptional case for `eq/ne` is a 64-bit modular difference of `−2^63`. Without a range guarantee use `TotalOrder` and `TotalEquality`. See the [boundary witness](FINDINGS.md#ct-07).
- **Share laws.** Local operations preserve actual shares. The two `sign` shares have fixed odd and even parity. If a caller requires a full-ring uniform split, use `Sign.Refreshed` with extra ideal preprocessing. In `Product` and `Extrema` a singleton returns the original shares. Longer folds produce fresh shares.
- **Composition.** [`Parallel.joint`](../MpcUC/Parallel.lean) pairs calls with independent coins and the same observer, allowing correlated inputs. [`WordGate.weighted`](../MpcUC/Weighted.lean) combines two independent fresh splits as `x+k·y`. The simulator samples the local share of `y` and recovers that of `x` from the final share. This retains the full transcript of every bit conversion. Both constructions operate within a single staged service.

## Three checks before composition

1. **Which sign test?** The [strict selector][act] gives `x · [x > 0]`. Implementing the test by the sign of `0 − x` fails at $-2^{63}$, as [`Logic.min_counterexample`](../MpcUC/CrypTen/Logic.lean) shows. `Activation.strict_signed` excludes that word. The layer uses `x · (1 − [x < 0])`. It gives the same mathematical ReLU even at zero, without a negation overflow. Its [prefix adder](../MpcUC/CrypTen/SPK.lean) has an [ideal AND version](../MpcUC/CrypTen/SPKShares.lean) and a version with binary Beaver records. The number of gates does not measure communication rounds.
2. **What does rounding depend on?** Both `(1,1)` and `(2,0)` reconstruct 2. Dividing each share by 2 yields reconstructed values 0 and 1. [`Rescale.no_plain_certificate`](../MpcUC/CrypTen/Rescale.lean) excludes any certificate for that 8-bit routine whose reconstructed ideal law depends only on the clear input, even on nonwrapping splits. `wrap_sign_flip` gives a 64-bit example where local division changes the sign. Separately, dropping the ideal comparison in [Algorithm 1][wrap] yields an **unsigned count** error with probability `x.toNat / 2^w` under a uniform mask. This differs from the signed error bound above.
3. **When does the view arrive?** [`Sequential.joint`](../MpcUC/Sequential.lean) requires a locally simulatable intermediate share and the same ideal output law for every valid intermediate pair. The subcall records arrive together at completion. For local division, [`boundary_certified`](../MpcUC/Boundary.lean) instead allows the local raw share at start. The observer’s early record includes the first stage transcript and the local quotient. [`Beaver.Timing.early_rejected`](../MpcUC/CrypTen/BeaverTiming.lean) rules out the same late-output certificate when the local triple and outgoing contributions arrive early, even though the output law is unchanged. This rejects a particular timing specification.

The [staged UC model](../README.md#security-model-and-limits) uses a joint server, static passive observation of at most one selected party, bounded oracle calls and atomic internal calls. A joint-law proof includes both output shares and the selected view. Ideal preprocessing, ideal calls named above and the chosen delivery schedule are assumptions. The results do not establish malicious security, arbitrary message scheduling, or end-to-end security of a whole network.

## Remaining obligations

| Operators | What still needs a proof |
| --- | --- |
| `argmax`, `argmin`, `max_pool2d` | Specify ties and private index outputs. Prove the joint law for overlapping pooling windows. |
| `prod` | Bound cumulative error against a real product, including per-step range conditions. |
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

[Examples](../Demo.lean) check matrix multiplication, convolution, selection and boundary cases on fixed tapes. The [axiom audit](../Audit.lean) covers every imported project declaration.

[paper]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Paper.pdf#page=5
[sup]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf
[table]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=11
[act]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=4
[wrap]: https://papers.neurips.cc/paper_files/paper/2021/file/2754518221cfbc8d25c13a06a4cb8421-Supplemental.pdf#page=2
