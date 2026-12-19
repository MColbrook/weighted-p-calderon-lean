module
public import ActualSmoothCenteredChartFlux
public import ActualJointFluxDerivativeHolder
/-! Actual Holder budgets for centered chart linear coefficients and the
true differentiated divergence load. They are derived from the SAME actual
gradient exponent, smooth joint flux and original scalar source on a compact
convex target window. No coefficient/load Holder certificate is supplied.
The original scalar source Holder bound is explicit and is never differentiated.
Attributed PDEAtlas/Mathlib/project proofs reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem exists_actual_centered_chart_holder_linear_data {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (hg : ContDiff ℝ ∞ g)
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : IsCompact S) (hConv : Convex ℝ S)
    (hST : S ⊆ E.target) (w f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C M β : ℝ≥0) (hβ : 0<β) (hβ1 : β≤1)
    (hGrad : HolderOnWith C β (gradient w) S) (hf : HolderOnWith M β f S)
    (k : Fin n) :
    ∃ KA KF : ℝ≥0,
      (∀ i j,HolderOnWith KA β (fun y =>
        fderiv ℝ (actualCenteredChartFlux E J g) (y,gradient w y)
          (0,EuclideanSpace.single j 1) i) S) ∧
      ∀ i,HolderOnWith KF β (fun y =>
        -fderiv ℝ (actualCenteredChartFlux E J g) (y,gradient w y)
          (EuclideanSpace.single k 1,0) i-(if i=k then f y else 0)) S := by
  classical
  let Z (y : EuclideanSpace ℝ (Fin n)) := (y,gradient w y)
  obtain ⟨CZ,hZ⟩ := exists_actual_joint_position_holder_on_compact hS hConv
    (gradient w) C β hβ1 hGrad
  obtain ⟨CD,hD⟩ := exists_actual_joint_flux_derivative_holder_on_compact_range
    (actualCenteredChartFlux E J g) (E.open_target.prod isOpen_univ)
    (actual_centered_chart_flux_joint_smooth_on_target E hE hEi J g hJ hg)
    (actual_centered_chart_flux_zero E J g 0) hS Z CZ β hβ hZ
    (fun y hy => ⟨hST hy,mem_univ _⟩)
  let D (y : EuclideanSpace ℝ (Fin n)) :=
    fderiv ℝ (actualCenteredChartFlux E J g) (Z y)
  refine ⟨CD,CD+M,?_,?_⟩
  · intro i j
    exact actual_joint_derivative_unit_coordinate_holder D CD β hD
      (0,EuclideanSpace.single j 1) (by simp) i
  · intro i
    let H (y : EuclideanSpace ℝ (Fin n)) := D y (EuclideanSpace.single k 1,0) i
    let R (y : EuclideanSpace ℝ (Fin n)) := if i=k then f y else 0
    have hH : HolderOnWith CD β H S :=
      actual_joint_derivative_unit_coordinate_holder D CD β hD
        (EuclideanSpace.single k 1,0) (by simp) i
    have hR : HolderOnWith M β R S := by
      by_cases hi : i=k
      · simpa only [R,hi,ite_true] using hf
      · intro x hx y hy
        simp only [R,hi,ite_false,edist_self]
        positivity
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hHx : ‖H x-H y‖≤(CD : ℝ)*dist x y^(β : ℝ) := by
      simpa only [dist_eq_norm] using hH.dist_le hx hy
    have hRx : ‖R x-R y‖≤(M : ℝ)*dist x y^(β : ℝ) := by
      simpa only [dist_eq_norm] using hR.dist_le hx hy
    change ‖(-H x-R x)-(-H y-R y)‖≤_
    have hSplit : (-H x-R x)-(-H y-R y)=-(H x-H y)-(R x-R y) := by ring
    rw [hSplit]
    calc
      _ ≤ ‖H x-H y‖+‖R x-R y‖ := by
        simpa only [norm_neg] using norm_sub_le (-(H x-H y)) (R x-R y)
      _ ≤ ((CD+M : ℝ≥0) : ℝ)*dist x y^(β : ℝ) := by
        simp only [NNReal.coe_add]
        nlinarith only [hHx,hRx]

end WeightedCalderon.CriticalRegularity
