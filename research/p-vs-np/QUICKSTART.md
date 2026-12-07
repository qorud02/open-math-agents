# Check a one-variable SAT instance in Lean

The example encodes the formula `(x₀)`, runs its verifier with two assignments, and checks
that the package theorem applies to this formula. It also checks the type of the general
theorem placing CNF-SAT in the Left to Solve model of NP. [Lean example](examples/CnfSatQuickstart.lean)

## Run the example

Install [Git](https://git-scm.com/downloads) and [Elan](https://github.com/leanprover/elan).
From a terminal, run the following commands. The sparse checkout fetches just the research
directory and top-level files. Allow time and disk space for the first Lean and Mathlib download.

```sh
git clone --depth 1 --filter=blob:none --sparse https://github.com/barislabs/open-math-agents.git lean-complexity
cd lean-complexity
git sparse-checkout set research/p-vs-np
cd research/p-vs-np
lake exe cache get
lake build +CnfSat
lake env lean -DwarningAsError=true examples/CnfSatQuickstart.lean
```

A successful run exits with code 0. The two `#guard` checks pass silently. Lean then
prints the specialised theorem type, the NP membership type and its axiom dependencies.
Try changing the first assignment to `[false]` in your local copy. The first guard will fail.

## Use the result in your own proof

Within this Lake package, import `CnfSat`. For any formula `f`, the theorem
`OMA.S_opg_p_vs_np.CnfSat.sat_encode f` lets you move between satisfiability of the
encoded bitstring and satisfiability of the formula. The example shows the exact types.

For the full package build and axiom audit, follow the [research README](README.md#reproduce).
For a failed build, include the command, your operating system, the output of `lean --version`
and the first error. If another proof uses this result, a link and the name of the theorem
you used would help guide maintenance. [Open a fork issue](https://github.com/barislabs/open-math-agents/issues/new)
