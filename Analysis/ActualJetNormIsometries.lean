module
public import ActualIteratedDerivativeHolderTransport

/-! Exact norm/Holder isometries for ACTUAL low Frechet jets. These keep
the full C2,alpha norm constants literal when passing between D2f and
D(fderiv f). No extra derivative or regularity is assumed.
Codex AI; attributed Mathlib actual curry-right
and zero-jet linear isometries, and reviewed Holder transport reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_norm_iteratedFDeriv_fderiv
    (k : ℕ) (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖=‖iteratedFDeriv ℝ (k+1) f x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.norm_map _).symm

theorem actual_norm_iteratedFDeriv_zero (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 0 f x‖=‖f x‖ := by
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.norm_map]

theorem actual_norm_iteratedFDeriv_one (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 1 f x‖=‖fderiv ℝ f x‖ := by
  calc
    _=‖iteratedFDeriv ℝ 0 (fderiv ℝ f) x‖ :=
      (actual_norm_iteratedFDeriv_fderiv 0 f x).symm
    _=_ := actual_norm_iteratedFDeriv_zero (fderiv ℝ f) x

theorem actual_norm_iteratedFDeriv_two (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖=‖fderiv ℝ (fderiv ℝ f) x‖ := by
  calc
    _=‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ :=
      (actual_norm_iteratedFDeriv_fderiv 1 f x).symm
    _=_ := actual_norm_iteratedFDeriv_one (fderiv ℝ f) x

theorem actual_holderOn_fderiv_iff_iteratedFDeriv_one
    (f : E → F) (S : Set E) (C a : ℝ≥0) :
    HolderOnWith C a (fderiv ℝ f) S ↔
      HolderOnWith C a (iteratedFDeriv ℝ 1 f) S :=
  (actual_holderOn_iteratedFDeriv_zero_iff (fderiv ℝ f) S C a).symm.trans
    (actual_holderOn_iteratedFDeriv_fderiv_iff 0 f S C a)

theorem actual_holderWith_second_fderiv_of_iteratedFDeriv_two
    (f : E → F) (C a : ℝ≥0)
    (h : HolderWith C a (iteratedFDeriv ℝ 2 f)) :
    HolderWith C a (fderiv ℝ (fderiv ℝ f)) := by
  have hOne : HolderOnWith C a (iteratedFDeriv ℝ 1 (fderiv ℝ f)) univ :=
    (actual_holderOn_iteratedFDeriv_fderiv_iff 1 f univ C a).mpr (h.holderOnWith univ)
  exact holderOnWith_univ.mp
    ((actual_holderOn_fderiv_iff_iteratedFDeriv_one (fderiv ℝ f) univ C a).mpr hOne)

end WeightedCalderon.CriticalRegularity
