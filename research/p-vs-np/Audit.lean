import Lean
import OMAStatements.S_opg_p_vs_np
import BitReduction
import CnfSat
import CnfTo3Cnf
import Control
import DenseRenumbering
import DictionaryConstruction
import DictionaryLookup
import Dimensions
import EndpointWriter
import GuardedEmission
import FinalPinNumbering
import FinalPinMachine
import VerifierFinalPins
import GuardedVerifier
import InitialPinMachine
import InitialPins
import InitialWitness
import LengthGate
import ManyOneReductions
import MultistackCnf
import NPClosure
import NPIntersection
import PackedVerifier
import PairReduction
import PairVerifier
import ParameterMachine
import RawThreeSat
import RestrictProgram
import RowClauseMachine
import RowTransducer
import Scanner
import SharedPinNumbering
import SuffixBits
import TableauRows
import TM2Control
import TM2FiniteAlphabet
import TM2Multistack
import TM2Tableau
import Transducer
import Translation
import Unary
import UnaryBlocks
import UpstreamBridge
import UpstreamR1
import VerifierCnf
import VerifierRowClauses
import VerifierSharedPins
import WitnessNormalForm
import WriterMachine

/-!
# Axiom audit for the research package

Audit every declaration from each explicitly imported research module, including private
lemmas and compiler-generated declarations. Mathlib and Lean enter as dependencies.
-/

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.imports.filterMap fun imp =>
    if imp.module == `Init || imp.module == `Lean then none else env.getModuleIdx? imp.module
  let allowedAxioms := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap ModuleIdx Nat := {}
  for (decl, idx) in env.const2ModIdx do
    if modules.contains idx then
      counts := counts.alter idx fun n => some (n.getD 0 + 1)
      for axiomName in ← collectAxioms decl do
        unless allowedAxioms.contains axiomName do
          throwError m!"Unexpected axiom {axiomName} in {decl}"
  for idx in modules do
    unless counts.contains idx do
      throwError m!"No declarations audited for {env.header.moduleNames[idx.toNat]!}"
  let total := counts.fold (fun sum _ count => sum + count) 0
  logInfo m!"Axiom audit passed for {total} declarations in {modules.size} modules."
