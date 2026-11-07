module

public import Solution
public import Lean

#print axioms Chapter02.psc_entry_exists_of_minimum
#print axioms Chapter05.PSQC.r_onV
#print axioms Chapter05.PSQC.t_onV
#print axioms Chapter05.PSQC.Mixed.Exec.Batch.primaryEvent_exists
#print axioms Chapter05.PSQC.Mixed.Exec.closed_gap_incumbent
#print axioms Chapter05.PSQC.Mixed.Exec.palomar_source_initialized_return
#print axioms Chapter05.PSQC.Mixed.Exec.palomar_source_selector_finite_return
#print axioms Chapter05.PSQC.Mixed.Exec.palomar_source_selector_integer_bound
#print axioms Chapter05.PSQC.Mixed.Exec.palomar_initialization_exists
#print axioms Chapter05.PSQC.Mixed.Exec.palomar_reachable_total_chain_bound
#print axioms Chapter05.PSQC.Mixed.Exec.palomar_stored_zero_exact

run_cmd Lean.Elab.Command.liftCoreM do
  let source ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.source_initialized_return
  let wrapperInfo ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.palomar_source_initialized_return
  unless source.type == wrapperInfo.type && source.levelParams == wrapperInfo.levelParams do
    throwError "Complete original source type mismatch for Chapter05.PSQC.Mixed.Exec.palomar_source_initialized_return"
  Lean.logInfo "SOURCE_FULL_TYPE_EQ Chapter05.PSQC.Mixed.Exec.palomar_source_initialized_return"

run_cmd Lean.Elab.Command.liftCoreM do
  let source ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.source_selector_finite_return
  let wrapperInfo ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.palomar_source_selector_finite_return
  unless source.type == wrapperInfo.type && source.levelParams == wrapperInfo.levelParams do
    throwError "Complete original source type mismatch for Chapter05.PSQC.Mixed.Exec.palomar_source_selector_finite_return"
  Lean.logInfo "SOURCE_FULL_TYPE_EQ Chapter05.PSQC.Mixed.Exec.palomar_source_selector_finite_return"

run_cmd Lean.Elab.Command.liftCoreM do
  let source ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.source_selector_integer_bound
  let wrapperInfo ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.palomar_source_selector_integer_bound
  unless source.type == wrapperInfo.type && source.levelParams == wrapperInfo.levelParams do
    throwError "Complete original source type mismatch for Chapter05.PSQC.Mixed.Exec.palomar_source_selector_integer_bound"
  Lean.logInfo "SOURCE_FULL_TYPE_EQ Chapter05.PSQC.Mixed.Exec.palomar_source_selector_integer_bound"

run_cmd Lean.Elab.Command.liftCoreM do
  let source ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.initialization_exists
  let wrapperInfo ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.palomar_initialization_exists
  unless source.type == wrapperInfo.type && source.levelParams == wrapperInfo.levelParams do
    throwError "Complete original source type mismatch for Chapter05.PSQC.Mixed.Exec.palomar_initialization_exists"
  Lean.logInfo "SOURCE_FULL_TYPE_EQ Chapter05.PSQC.Mixed.Exec.palomar_initialization_exists"

run_cmd Lean.Elab.Command.liftCoreM do
  let source ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.reachable_total_chain_bound
  let wrapperInfo ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.palomar_reachable_total_chain_bound
  unless source.type == wrapperInfo.type && source.levelParams == wrapperInfo.levelParams do
    throwError "Complete original source type mismatch for Chapter05.PSQC.Mixed.Exec.palomar_reachable_total_chain_bound"
  Lean.logInfo "SOURCE_FULL_TYPE_EQ Chapter05.PSQC.Mixed.Exec.palomar_reachable_total_chain_bound"

run_cmd Lean.Elab.Command.liftCoreM do
  let source ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.stored_zero_exact
  let wrapperInfo ← Lean.getConstInfo ``Chapter05.PSQC.Mixed.Exec.palomar_stored_zero_exact
  unless source.type == wrapperInfo.type && source.levelParams == wrapperInfo.levelParams do
    throwError "Complete original source type mismatch for Chapter05.PSQC.Mixed.Exec.palomar_stored_zero_exact"
  Lean.logInfo "SOURCE_FULL_TYPE_EQ Chapter05.PSQC.Mixed.Exec.palomar_stored_zero_exact"

-- Completed numeral witness remains recursively body-compared, not a selected theorem exemption.
#print axioms Chapter05.Quadratic.safeScale._proof_1

-- Exact completed standard source-proof propositions; no research credit.
#print axioms Chapter05.Quadratic.curvature._proof_2
#print axioms Chapter05.Quadratic.curvature._proof_3
#print axioms Chapter05.PSQC.psqcRow._proof_1

-- Exact completed source compiler supports, not research results.
#print axioms Chapter02.PSCData.fiberRows._proof_1
#print axioms Chapter02.PSCData.fiberRows._proof_2
#print axioms Chapter02.PSCAnchor.normalW._proof_1
#print axioms Chapter02.PSCAnchor.normalW._proof_2
#print axioms Chapter05.PSQC.Mixed.pointW._proof_1
#print axioms Chapter05.PSQC.Mixed.couplingLinear._proof_1
#print axioms Chapter05.Quadratic.curvature._proof_1
