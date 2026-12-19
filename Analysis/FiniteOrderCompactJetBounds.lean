module
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Actual global finite jet bounds for a compact scalar/function of only Ck
regularity. This is the finite-order version of Mathlib's attributed
HasCompactSupport.exists_bound_iteratedFDeriv; no C infinity or supplied
derivative bound is required. Constants follow the actual function and k,
before all points and derivative orders up to k. Codex AI with Mathlib reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_finite_order_compact_jet_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ,0≤C ∧ ∀ j≤k,∀ x,‖iteratedFDeriv ℝ j f x‖≤C := by
  classical
  have hEach (j : Fin (k+1)) : ∃ C : ℝ,∀ x,‖iteratedFDeriv ℝ j.val f x‖≤C :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).bounded_above_of_compact_support
      (hfc.iteratedFDeriv j.val)
  choose A hA using hEach
  let C := 1+∑ j : Fin (k+1),max (A j) 0
  have hC : 0≤C := by dsimp[C]; positivity
  refine ⟨C,hC,?_⟩
  intro j hj x
  let i : Fin (k+1) := ⟨j,by omega⟩
  have hs : max (A i) 0≤∑ t : Fin (k+1),max (A t) 0 :=
    Finset.single_le_sum (fun t _ => le_max_right (A t) 0) (Finset.mem_univ i)
  exact (hA i x).trans ((le_max_left _ _).trans
    (hs.trans (le_add_of_nonneg_left zero_le_one)))

end WeightedCalderon.CriticalRegularity
