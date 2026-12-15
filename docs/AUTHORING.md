# Prove your own two-party protocol in Lean

[简体中文](AUTHORING.zh-CN.md) · [Home](../README.md) · [Complete template](../MpcUC/Examples/PrivateAnd.lean) · [Four failure cases](../MpcUC/Examples/PrivateAndFailures.lean)

An author needs two answers. Does the honest execution return a result, and does every result satisfy the specification? Can a simulator reproduce everything one party sees, including correlations with both outputs, using only the permitted disclosures?

[`Contract`](../MpcUC/Authoring.lean) separates these questions. The correctness proof stands on its own even if you later find a counterexample to security.

```text
inputs + sample + post + sound ───▶ Contract
real + post ──▶ correct ──────────▶ honest
real + Contract + plan ──▶ joint ─▶ certified ─▶ operator ─▶ secure
```

## 1. Choose the claim

Fill in this table for your protocol before opening Lean. The running example computes a private AND.

| Write down | Private AND |
| --- | --- |
| Who submits what? Which requests are valid? | Alice submits a bit `x` and Bob a bit `y`. All four combinations are valid. |
| Who receives what? With what distribution? | Each gets one share. The first is a fresh uniform bit `r` and the second is `r ⊕ (x ∧ y)`. |
| How can someone check the answer independently? | The XOR of the two output shares must equal `x ∧ y`. |
| What does each party see at start and finish? | At start, its own input. At finish, Alice sees the pad and both offered messages. Bob sees the selected message. |
| What resources and observation model are assumed? | One atomic [ideal 1-out-of-2 OT](../MpcUC/IdealOT.lean). Parties follow the protocol. At most one statically corrupted party is observed per session. |

The standard interface gives the simulator the local submission at start and the local output at finish. The network also sees the phase and whether decoding succeeded, and can abort. If your policy allows more disclosure, document why and when, then use [`PortUC.Spec`](../MpcUC/Operator.lean) directly. Independently scheduled messages require a separate machine model. If you only have a fixed-width function, start with the [GMW reference circuit](../MpcUC/Examples/Relu.lean).

## 2. Try a two-line change

Follow the [setup instructions](../README.md). From the repository root, choose an unused filename and run the unchanged template first.

```sh
lake build
cp -i MpcUC/Examples/PrivateAnd.lean MyGate.lean
lake env lean -DwarningAsError=true MyGate.lean
```

In the copy, change both occurrences of `Examples.PrivateAnd` to `MyGate`. Try replacing AND with OR. Run the last command again after each edit.

1. Change the body of `target` from `x && y` to `x || y`. The proofs of `correct` and `joint` now fail. At `x = false, y = true` the old protocol reconstructs false while the new target requires true.
2. Change the body of `offer` from `(r, r ^^ x)` to `(r ^^ x, !r)`. If `y` is false, Bob receives `r ⊕ x` and the shares reconstruct `x`. If `y` is true, Bob receives `¬r` and they reconstruct true. Both proofs pass again. The same `plan` can rebuild the messages from Alice’s input and output.

This exercise keeps the interface fixed. Before submitting your own work, update the protocol description at the top and review each definition below.

## 3. Replace the example with your protocol

| In the template | What to define or prove | What to reuse |
| --- | --- | --- |
| `contract.inputs` | In `Contract A Q B`, `A` is one submission, `Q` a valid joint request and `B` one output. | Use `Inputs.pair` if every pair is valid. For bounds or public parameters, prove [`Inputs.exact_input`](../MpcUC/Upstream/Decoders.lean) so the decoder accepts exactly the valid encodings. |
| `target`, `post`, `sample` | Define the target, acceptable results and ideal output law independently. Prove `sound` on every leaf of the sampler. | `contract.spec` supplies local disclosure projections and proves the output law is independent of the observer. |
| `step`, `real` | Model each observer. `p = false` selects Alice and `true` selects Bob. `real p q` jointly samples both outputs, the early record and the late record. | Use `Draw.pure`, `Draw.coin` and `Draw.bind` for finite randomness. Share a draw wherever two events must be correlated. |
| `correct`, `honest` | Prove `post` for every legal request and every random branch. | `contract.honest` gives existence and correctness of returned values on the specified [honest schedule](../MpcUC/Upstream/Run.lean) without using a simulator. |
| `plan`, `joint` | Generate an early record and a callback from the local submission. The callback receives only the local output. Prove `contract.Matches real plan` for the joint law of both outputs and both records. | Use the exact check below for small cases. For large words, see how [share refresh](examples/Refresh.lean) reindexes a uniform mask. |
| `certified`, `operator`, `secure` | Keep the ideal service, decoder and disclosure schedule aligned. | `contract.certify joint` and `contract.operator certified` package the operator. `operator.realization` gives a Frontier UC `Realizes` theorem for the staged server. |

**Review the model by hand.** The joint program `real` can read the entire request. Lean cannot tell if you omitted a party’s randomness, messages, branches or intermediate values. Check whether local submissions or ideal outputs encode information that should be private. An always-true `post` or a `sample` copied from the implementation can give you a theorem with little practical meaning.

## 4. Find evidence when a proof fails

Run this in a separate file, or run `lake env lean Demo.lean`. Use synthetic data only. The diagnostic reveals both outputs and private records.

```lean
import MpcUC.Examples.PrivateAndFailures
open Examples.PrivateAnd

#eval contract.mismatch real plan false (true, false)
#eval contract.mismatch real badPlan false (true, false)
#eval ((real false (true, false)).mass witness,
       (contract.replay badPlan false (true, false)).mass witness)
```

The first result is `none`. The second gives an event in which both outputs are false, Alice’s input is true, the pad is false and the offered pair is `(false, true)`. The third shows probability `1/2` in the real protocol and `0` under the proposed simulator. This simulator forgot to XOR Alice’s input into the second message.

For your own protocol, add `import MpcUC.Diagnostics` at the top of your copy and run `#eval contract.mismatch real plan false (true, false)` after defining `plan`. Replace the last two arguments with a party and a valid request. The output and both record types need `DecidableEq` for the check and `Repr` to display the result.

The [exact checker](../MpcUC/Diagnostics.lean) enumerates both finite coin trees and compares rational probabilities. `Contract.matches_iff` proves that receiving `none` for **both parties and every valid request** is equivalent to the joint law for this plan. See `checked_joint`. A single check covers just that input and party. The cost is quadratic in the number of leaves. Use symbolic proofs for wide masks.

| Evidence | Conclusion | Checked example |
| --- | --- | --- |
| A request and a random branch reconstruct the wrong value | `Correct` fails. Check choice bits, signedness, widths and truncation. | `swapped_incorrect` |
| Reconstruction works but a share has the wrong probability | The required output law rules out certification. Inspect mask generation. | `fixed_rejected` |
| Outputs match but the early record distinguishes requests with the same local input | Use `Contract.early_eq` to rule out every `Certified` proof for this specification. | `broadcast_rejected` |
| The proposed simulator fails the joint test | This `plan` fails. Here a different simulator succeeds for the very same protocol. | `bad_plan_rejected` and `secure` |
| A tactic fails, times out or leaves a goal open | The proof is unfinished. Reduce the input, unfold the definitions and look for a counterexample or a missing lemma. | An error alone cannot establish insecurity. |

## 5. Hand off the result

Append these two lines to `MyGate.lean` and rerun the command in step 2. Review theorem statements, premises and transitive axioms. This project allows only `propext`, `Classical.choice` and `Quot.sound`.

```text
#print axioms MyGate.honest
#print axioms MyGate.secure
```

Check your copy with `-DwarningAsError=true`. The repository audit covers project modules imported by `MpcUC.lean`. A standalone file at the repository root is outside that audit. To include it, use a unique namespace, put the file under `MpcUC/`, import it in `MpcUC.lean` and run [`./verify.sh`](../verify.sh).

Report `honest`, `secure`, the input domain, permitted disclosures, ideal resources and omissions. For fixed-point operators, prove [decoding, range and error bounds](../MpcUC/Upstream/Error.lean) separately. To reuse an operator, prove the caller’s goal with ideal calls and bound their number before applying [`Operator.compose`](../MpcUC/Upstream/Operators.lean). Concrete OT, message scheduling and correspondence with source code each need their own proofs.
