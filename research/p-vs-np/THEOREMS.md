# Theorem index

Names below identify the exact Lean declarations in the linked source. The machine
certificates use Mathlib's `TM2ComputableInPolyTime` over finite multi-stack TM2s.

## Complexity classes and verifier interfaces

| Lean declaration | Statement |
| --- | --- |
| [PairVerifier.lean](PairVerifier.lean) `pClass_subset_npClass` | `PClass ⊆ NPClass`. The machine for `firstComponentVerifier` runs the original decider on the instance part of a canonical bit pair. |
| [PairVerifier.lean](PairVerifier.lean) `pClass_ne_npClass_iff` | `PClass ≠ NPClass ↔ ∃ L, L ∈ NPClass ∧ L ∉ PClass`. |
| [WitnessNormalForm.lean](WitnessNormalForm.lean) `npClass_exactPolynomial` | Each NP language has a polynomial-time verifier with equivalent existential membership over witnesses of exactly `q.eval x.length` bits for some `q`. |
| [GuardedVerifier.lean](GuardedVerifier.lean) `LengthGate.npClass_exactMonomial` | Each NP language admits a verifier for witnesses of exactly `x.length ^ d + d` bits. Any accepting witness has that length. [Control](Control.lean), [Unary](Unary.lean), [Scanner](Scanner.lean) and the [gate](LengthGate.lean) supply the machine operations and runtime certificates. |
| [UpstreamBridge.lean](UpstreamBridge.lean) `discharge_H1`, `H2_iff_separation` | `H1` holds for the [fixed-length reduction](UpstreamR1.lean), and its hypothesis `H2` is equivalent to `PClass ≠ NPClass`. |
| [ManyOneReductions.lean](ManyOneReductions.lean) `PolyTimeManyOne.refl`, `.trans`, `.mem_PClass` | Polynomial-time many-one reductions are reflexive and transitive. A language reducing to a member of `PClass` is itself in `PClass`. |
| [NPClosure.lean](NPClosure.lean) `PolyTimeManyOne.mem_NPClass` | A language reducing to a member of `NPClass` is itself in `NPClass`. [PairReduction.lean](PairReduction.lean) certifies the instance-rewriting machine that retains the witness. |
| [NPIntersection.lean](NPIntersection.lean) `mem_NPClass_inter`, `mem_NPClass_union` | `NPClass` is closed under pointwise Boolean intersection and union. [PackedVerifier.lean](PackedVerifier.lean) certifies the paired witness machine. |

## SAT and 3-SAT

| Lean declaration | Statement |
| --- | --- |
| [CnfSat.lean](CnfSat.lean) `verifierMachine`, `sat_iff_verifier`, `sat_mem_NPClass` | Unary-index CNF-SAT on raw bitstrings is in NP. A positive instance has a certificate of length at most the input length. An accepting verifier run certifies a well-formed SAT input. |
| [CnfTo3Cnf.lean](CnfTo3Cnf.lean) `reduce_satisfiable`, `reduce_width` | Clause splitting preserves satisfiability in both directions and produces clauses of width at most three. |
| [BitReduction.lean](BitReduction.lean) `reduceBits_correct`, `reduceBits_length` and [Transducer.lean](Transducer.lean) `reduceBitsMachine` | The raw translation has a polynomial output bound, preserves the SAT answer on all inputs, and has a polynomial-time TM2 implementation. |
| [RawThreeSat.lean](RawThreeSat.lean) `widthGateMachine`, `verifierThreeMachine`, `satThree_mem_NPClass`, `sat_manyOne_satThree` | A raw input belongs to 3-SAT exactly when it encodes a satisfiable CNF with each clause of width at most three. This language is in NP and CNF-SAT reduces to it. |
| [RawThreeSat.lean](RawThreeSat.lean) `satThree_complete_of_sat_hard`, `satThree_mem_PClass_iff_eq_of_sat_hard` | Given `∀ L ∈ NPClass, PolyTimeManyOne L CnfSat.sat`, 3-SAT is NP-complete and belongs to P exactly when P equals NP. |
| [DenseRenumbering.lean](DenseRenumbering.lean) `sat_renumber`, `sat_translate` | Assigning dense variable indices preserves satisfiability. Binary-index CNF membership agrees with unary-index CNF membership after translation. |
| [DictionaryLookup.lean](DictionaryLookup.lean) `dictionaryLookupMachine` and [DictionaryConstruction.lean](DictionaryConstruction.lean) `dictionaryConstructionMachine` | Polynomial-time TM2 certificates for dense-index lookup and canonical dictionary construction from raw binary CNF. |
| [Translation.lean](Translation.lean) `translationMachine`, `translationMachine_steps_le`, `translationMachine_preserves_sat` | A full binary-to-unary CNF translator has a certified clock of `30 * n^2 + 60 * n + 20` steps and preserves SAT on every raw bitstring. |

## Cook–Levin components

| Lean declaration | Statement |
| --- | --- |
| [TM2Tableau.lean](TM2Tableau.lean) `runStmt_sound`, `runStmt_complete`, `sat_encodeTrace_iff` | The bounded row interpreter agrees with Mathlib TM2 steps. The single-stack CNF represents its bounded accepting traces given a finite numbering of cell values. |
| [TM2Control.lean](TM2Control.lean) `sat_encodeControl_iff_haltsWithin`, `encodeControl_length_le` | The guarded single-stack CNF represents actual bounded runs with a free witness suffix, configuration-dependent dispatch and an explicit unary bit-length bound. |
| [TM2Multistack.lean](TM2Multistack.lean) `verifierTableau_iff` and [TM2FiniteAlphabet.lean](TM2FiniteAlphabet.lean) `finiteVerifierTableau_iff` | A general verifier tableau exists exactly when a witness of length at most `b` is accepted. A finite supported alphabet for each stack suffices. `atom_card` and `unaryIndex_lt` bound the dense indices. |
| [InitialWitness.lean](InitialWitness.lean) `holds_initialClauses`, `encodedInitial_length_le` | The initial clauses enforce the exact instance prefix, a bounded witness suffix and the exact initial control and other stacks. The unary output has a checked size bound. |
| [MultistackCnf.lean](MultistackCnf.lean) `holds_stmtClauses`, `sat_bounded_run_iff`, `encodeTableau_length_le` | The finite-alphabet CNF represents entire bounded multi-stack TM2 runs, including the exact accepting endpoint, with a checked unary bit-length bound. |
| [RestrictProgram.lean](RestrictProgram.lean) `nextRow_restrict_iff` | Restricting a verifier program to the supported alphabets preserves the bounded successor relation, including overflow behaviour. |
| [Dimensions.lean](Dimensions.lean) `parameterTableau_iff` and [ParameterMachine.lean](ParameterMachine.lean) `computes` | The fixed verifier's dimension and witness-cap fields suffice for the tableau and can be emitted as an exact unary parameter word by a polynomial-time TM2. |
| [VerifierCnf.lean](VerifierCnf.lean) `sat_verifierCnf_iff`, `verifierCnf_length_le` | `CnfSat.sat (verifierCnf M b x)` is equivalent to `∃ u, u.length ≤ b.eval x.length ∧ R (x, u) = true`. The exact encoded output length is bounded by the evaluation of `cnfSizePolynomial M b` at `x.length`. |
| [TableauRows.lean](TableauRows.lean) `rows_eq_encoder` and [RowTransducer.lean](RowTransducer.lean) `machine_outputs_encodeTrace_prefix` | The restricted writer emits the exact one-hot row prefix of the single-stack encoder. |
| [SuffixBits.lean](SuffixBits.lean) `encodeTrace_eq_writer_blocks` and [EndpointWriter.lean](EndpointWriter.lean) `machine_outputs_encodeTrace_endpoints` | The restricted encoder splits into row, endpoint and transition streams. The checked endpoint machine emits its two endpoint streams. [WriterMachine](WriterMachine.lean) and [UnaryBlocks](UnaryBlocks.lean) provide machine operations. |
| [InitialPins.lean](InitialPins.lean) `pinSlots_eq_original`, `established_numbering` | Ordered numeric pins for the framed instance and padding give the established initial-clause atoms and output bits after relabelling to the verifier encoder's numbering. |
| [InitialPinMachine.lean](InitialPinMachine.lean) `pinsMachine`, `run_exact_initial_pins` | A TM2 takes the parameter word and emits the framed instance and trailing padding units in order at the writer's concrete indices. Its clock is `100 * (L + 1)^2` for parameter word length `L`. |
| [GuardedEmission.lean](GuardedEmission.lean) `emitAdjacent_bits`, `emitAdjacent_work_le` | The template-based Lean emitter gives the exact ordered bits for an adjacent-row transition and bounds its work under the module's cost definition. |
| [FinalPinNumbering.lean](FinalPinNumbering.lean) `number_pinRow` | With the pinned atoms first, the final-row clauses encode as ordered positive units. |
| [FinalPinMachine.lean](FinalPinMachine.lean) `run_pinsMachine` | From a unary width field of length `L = w + 1`, the multi-stack TM2 emits the final pins and halts within `P * (6 * P + 16) + 4 * L + 8` steps for `P = 2 + K * L` and fixed stack count `K`. |
| [VerifierFinalPins.lean](VerifierFinalPins.lean) `run_verifier_final_pins`, `renumbered_eq_append` | For a canonical verifier, these bits are the exact final suffix of the renumbered CNF. Relabelling its literals recovers the original formula. |
| [SharedPinNumbering.lean](SharedPinNumbering.lean) `sharedEquiv`, `initialAtom_mem_final_zero`, `sharedIndex_of_mem_final`, `sharedIndex_initial` | A complete, duplicate-free numbering with inverse lookup. At time zero, a matching final cell value keeps its final ID. Distinct rows have the initial address law `2 + K * w + (3 * i + s)`. |
| [VerifierSharedPins.lean](VerifierSharedPins.lean) `number_shared_initialPins`, `number_shared_initialPins_add`, `run_shared_final_pins` | Total lookup translates the initial writer's exact clause list. The offset is valid for distinct rows. With canonical key order, the existing final TM2 has the same output and clock. |
| [VerifierSharedPins.lean](VerifierSharedPins.lean) `sharedVerifierCnf_eq_pinBlocks`, `shared_renaming_number`, `sat_shared_number_iff`, `sat_sharedVerifierCnf_iff` | The translated initial units and final output occupy their original positions in the formula. The inverse translation recovers the original clauses in order with polarities intact. Satisfiability and the canonical bounded-witness predicate are preserved. |
| [RowClauseMachine.lean](RowClauseMachine.lean) `rowMachine`, `run_rowMachine` | A finite TM2 writes the exact one-hot formula for any framed sequence of bounded-arity, duplicate-free unary ID lists and halts within the quadratic clock `rowTime`. |
| [VerifierRowClauses.lean](VerifierRowClauses.lean) `clauses_rowIDInput`, `run_sharedRow` | With duplicate-free value enumerations, the input supplied in slot and value order yields exactly `number (sharedIndex …) (rowClauses …)`. |
