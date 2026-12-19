module
public import CompactPhysicalDiffeomorphismGerm
import Mathlib.Tactic
/-! Equality with a genuine locally smooth physical map extends
to the actual compact closure of a bounded room. A real compact
smooth representative is constructed only as an auxiliary proof
device; the conclusion retains the ORIGINAL physical map.
Codex AI; actual compact cutoff and
Mathlib continuous closed-set equality reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem actual_local_physical_map_eq_on_closure
    (F : OpenPartialHomeomorph (X n) (X n))
    (hF : ContDiffOn ℝ ∞ F F.source)
    (L : X n→X n) (hL : Continuous L)
    (O : Set (X n)) (hO : Bornology.IsBounded O)
    (hCl : closure O⊆F.source) (hEq : EqOn L F O) :
    EqOn L F (closure O) := by
  obtain ⟨V,G,_hV,hKV,_hVU,_hClV,_hVb,hG,hGF⟩ :=
    exists_actual_global_smooth_map_near_compact F.source F.open_source F hF
      (closure O) hO.isCompact_closure hCl
  have hLG : EqOn L G O := fun x hx =>
    (hEq hx).trans (hGF (hKV (subset_closure hx))).symm
  have hLGCl := hLG.closure hL hG.continuous
  exact fun x hx => (hLGCl hx).trans (hGF (hKV hx))

end WeightedCalderon.GreenSource
