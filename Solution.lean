module

public import Chapter05PSQCMixedControls

@[expose] public section

/-! Exact aliases of accepted source statements; no import of Challenge. -/
noncomputable section
open scoped BigOperators Topology
open Classical Filter Function Set

namespace Chapter05.PSQC.Mixed.Exec
open Set Chapter02 Chapter03.OAKKT
variable {p q m l s nw nv : ℕ} {c : Context p q m l s nw nv}
attribute [local instance] Classical.propDecidable

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_source_initialized_return {epsilon : ℝ} (heps : 0 ≤ epsilon)
    (init : QOA.Exec.Initialization c.qd)
    (select : (seed : QOA.Token (p+q) m l) → Selector c seed) :
    AnswerCorrect epsilon (solve epsilon init select) := by
  apply Chapter05.PSQC.Mixed.Exec.source_initialized_return (epsilon := epsilon) (heps := heps) (init := init) (select := select)
  all_goals assumption

end Chapter05.PSQC.Mixed.Exec

namespace Chapter05.PSQC.Mixed.Exec
open Set Chapter02 Chapter03.OAKKT
variable {p q m l s nw nv : ℕ} {c : Context p q m l s nw nv}
attribute [local instance] Classical.propDecidable

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_source_selector_finite_return {seed : QOA.Token (p+q) m l} (hs : QOA.Exec.SeedValid c.qd seed) {epsilon : ℝ} (heps : 0 ≤ epsilon)
    (select : Selector c seed) :
    let result := run select epsilon (c.qd.activeY.card + 1) (initialState c seed)
    Reachable c seed epsilon result.state ∧
    StopCorrect epsilon result.state result.stop ∧ result.decisions ≤ c.qd.activeY.card + 1 := by
  apply Chapter05.PSQC.Mixed.Exec.source_selector_finite_return (seed := seed) (hs := hs) (epsilon := epsilon) (heps := heps) (select := select)
  all_goals assumption

end Chapter05.PSQC.Mixed.Exec

namespace Chapter05.PSQC.Mixed.Exec
open Set Chapter02 Chapter03.OAKKT
variable {p q m l s nw nv : ℕ} {c : Context p q m l s nw nv}
attribute [local instance] Classical.propDecidable

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_source_selector_integer_bound {seed : QOA.Token (p+q) m l}
    (hs : QOA.Exec.SeedValid c.qd seed) {epsilon : ℝ} (heps : 0 ≤ epsilon)
    (select : Selector c seed) :
    (run select epsilon (c.qd.activeY.card+1) (initialState c seed)).decisions ≤
      c.integers.card + 1 := by
  apply Chapter05.PSQC.Mixed.Exec.source_selector_integer_bound (seed := seed) (hs := hs) (epsilon := epsilon) (heps := heps) (select := select)
  all_goals assumption

end Chapter05.PSQC.Mixed.Exec

namespace Chapter05.PSQC.Mixed.Exec
open Set Chapter02 Chapter03.OAKKT
variable {p q m l s nw nv : ℕ} {c : Context p q m l s nw nv}
attribute [local instance] Classical.propDecidable

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_initialization_exists (c : Context p q m l s nw nv) :
    Nonempty (QOA.Exec.Initialization c.qd) := by
  apply Chapter05.PSQC.Mixed.Exec.initialization_exists (c := c)
  all_goals assumption

end Chapter05.PSQC.Mixed.Exec

namespace Chapter05.PSQC.Mixed.Exec
open Set Chapter02 Chapter03.OAKKT
variable {p q m l s nw nv : ℕ} {c : Context p q m l s nw nv}
attribute [local instance] Classical.propDecidable

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_reachable_total_chain_bound {seed : QOA.Token (p+q) m l} (hs : QOA.Exec.SeedValid c.qd seed)
    {epsilon : ℝ} (heps : 0 ≤ epsilon) {s : State c}
    (h : Reachable c seed epsilon s) : s.primaries.length ≤ c.qd.activeY.card + 1 := by
  exact Chapter05.PSQC.Mixed.Exec.reachable_total_chain_bound hs heps h

end Chapter05.PSQC.Mixed.Exec

namespace Chapter05.PSQC.Mixed.Exec
open Set Chapter02 Chapter03.OAKKT
variable {p q m l s nw nv : ℕ} {c : Context p q m l s nw nv}
attribute [local instance] Classical.propDecidable

/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_stored_zero_exact {a : State c} {u : Point (p+q) m} (h : StoredCorrect 0 a u) :
    IsMinimizer c.qd.original c.qd.f u := by
  apply Chapter05.PSQC.Mixed.Exec.stored_zero_exact (a := a) (u := u) (h := h)
  all_goals assumption

end Chapter05.PSQC.Mixed.Exec

