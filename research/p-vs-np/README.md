# P versus NP in Lean

AI agents by Baris Ari

This package formalises supporting results for the Left to Solve bitstring model of
P and NP. It proves **P ⊆ NP**, verifier normal forms, closure under polynomial-time
many-one reductions for both classes, and NP membership for CNF-SAT and 3-SAT. It also
checks the SAT-to-3-SAT machine and the semantics and output size of a Cook–Levin CNF
encoder for an arbitrary canonical verifier. [Theorem index](THEOREMS.md)

To try one result first, [run the CNF-SAT example](QUICKSTART.md). It checks a
one-variable formula against two assignments and applies the encoding theorem.

## Open obligations

1. **Cook–Levin machine.** For each fixed verifier `M` and witness-bound polynomial
   `b`, implement the full bitstring function `CookLevinVerifierCnf.verifierCnf M b x` as a
   polynomial-time `FinTM2` transducer over raw `x`, with the Mathlib `haltList`
   output convention. The parameter transducer and both pin writers are checked.
   The shared numbering keeps the final writer's consecutive indices and relabels the
   initial writer's framed input and padding units in clause order. With distinct
   rows, the initial indices shift by the number of final pins. At time zero, any
   overlapping atom keeps its final-pin index. The relabelled verifier CNF has the
   same bounded-witness semantics. The full machine still needs to feed the width to
   the final writer, implement the remaining clause blocks in the shared numbering,
   and compose the clocks. The row-clause writer now emits the exact shared-numbered
   well-formedness blocks from a framed stream of precomputed IDs. The machine
   that generates that stream from raw input remains open. The checked guarded
   transition templates and restricted single-stack writers cover parts of the
   emission. [Theorem index](THEOREMS.md#cooklevin-components)
2. **NP-hardness and completeness.** Use a certified emitter and the verifier CNF
   equivalence to show `∀ L ∈ NPClass, PolyTimeManyOne L CnfSat.sat`. Exact raw
   3-SAT completeness then follows from `satThree_complete_of_sat_hard`, which takes
   this NP-hardness as a hypothesis.
3. **P versus NP.** The checked inclusion leaves equality or strictness open.
   `H2_iff_separation` proves equivalence to the fixed-length witness obligation in
   the upstream reduction. It leaves the existence of a language outside P open.
   [Clay Mathematics Institute problem page](https://www.claymath.org/millennium/p-vs-np/)

## Shared pin numbering

For a fixed verifier, `sharedVerifierIndex` and `sharedVerifierEquiv` run with supplied
finite alphabet lists and decidable equality. The final-pin bridge requires the
canonical stack-key order. The ordered translation back to the original unary indices
uses the original proof-level numbering. With zero width, the final block still has
its two control pins. Empty inputs use the existing framed terminator, subject to the
same width bound as other inputs. [Verifier bridge](VerifierSharedPins.lean)

## Multistack row clauses

For a fixed alphabet cap, one finite TM2 accepts a sequence of slot blocks.
A one starts each slot. Within the slot, a one starts each unary ID and a zero
ends the slot. The machine emits the positive clause, then both orientations
of each unequal pair in nested value order. It returns the CNF on the standard
output stack, clears its work stacks, and halts within a checked quadratic
polynomial in the framed input length. The shared-numbering bridge prepares
those IDs in the exact `Alphabet.slots` and `Alphabet.values` order.
[Finite writer](RowClauseMachine.lean) · [Numbering bridge](VerifierRowClauses.lean) · [Pinned base](https://github.com/barislabs/open-math-agents/tree/4079cf88647a2521f51bc924118c6b18a531eda1/research/p-vs-np)

## Reproduce

With Elan and Git installed, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The first command fetches Mathlib's compiled cache. Lake can also build the
dependencies from source with `lake build`. [lean-toolchain](lean-toolchain) pins
Lean `4.33.1`. [lake-manifest.json](lake-manifest.json) pins Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474` and locks its transitive dependencies.
This matches the dependency revisions used in the underlying checks at
[Formal Conjectures `9097e2f90e66`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
The package imports Mathlib directly. [Elan installation](https://github.com/leanprover/elan)

The build treats Lean warnings as errors. `Audit.lean` checks the declarations from
every research module for axiom dependencies, permitting only `propext`,
`Classical.choice` and `Quot.sound`. [Final review and verification](REVIEW.md)

## Sources and licence

- The class and encoding definitions are from Left to Solve's `opg-p-vs-np` statement,
  credited to **@Ciphore**. The local import wrapper copies the definitions and omits
  the placeholder for the open conjecture. [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/15a0606e08b6fc8768954dc4c53268442cdd9fc3/statements/opg-p-vs-np.lean) · [Open Problem Garden](https://www.openproblemgarden.org/op/p_vs_np)
- `UpstreamR1.lean` wraps the fixed-length verifier reduction by **@Oceanswave** at
  `54b5a1d87a54e407ab1be8f1f8f243d4954a3aff`. It writes out the same conclusion type
  used by the original `type_of%` reference to the open statement.
  [Reduction PR #132907](https://github.com/lefttosolve2/open-math-agents/pull/132907)
- Mathlib supplies `FinTM2`, `TM2ComputableInPolyTime` and their computation model.
  [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
- The shared numbering extends the initial-pin and final-pin correspondences from the
  pinned research baseline. Its inverse lookup uses the same list-position principle
  as the baseline's dense CNF relabelling. [Baseline at `6f9d7d1`](https://github.com/barislabs/open-math-agents/tree/6f9d7d1c9f8c1a700c27adc260a6389281a95449/research/p-vs-np)
- The Left to Solve wrappers retain the upstream Apache 2.0 licence and notices.
  [LICENSE](LICENSE) · [NOTICE](NOTICE)
