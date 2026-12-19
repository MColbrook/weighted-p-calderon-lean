module
public import ActualJointFluxDerivativeHolder
public import ActualSmoothCenteredChartFlux
public import Mathlib.Analysis.Calculus.Gradient.Basic
/-! The actual flat scalar source inherits the original gradient Holder
exponent. Its full inverse-chart volume Jacobian is retained. All constants
are derived from smooth maps, the original actual Holder derivative and compact
chart geometry. No differentiated scalar source or forcing Holder certificate
is assumed. Attributed PDEAtlas Holder calculus, Mathlib Riesz isometry,
chart Jacobian calculus and project bounded bilinear estimates; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Schauder
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

theorem exists_actual_chart_position_gradient_source_holder {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 1 u)
    (Cu β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hDu : HolderWith Cu β (fderiv ℝ u))
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hH : ContDiff ℝ 1 H)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hConv : Convex ℝ S) (hST : S ⊆ E.target) :
    ∃ C : ℝ≥0,HolderOnWith C β (fun y =>
      inverseChartJacobianWeight E y*H (E.symm y,gradient u (E.symm y))) S := by
  have hGrad : HolderWith Cu β (gradient u) := by
    apply holderOnWith_univ.mp
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u x)-
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u y)‖ ≤ _
    rw [← map_sub,(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map]
    simpa only [dist_eq_norm] using hDu.dist_le x y
  obtain ⟨L,hLip⟩ :=
    ((hEi.of_le (by simp) : ContDiff ℝ 1 (fun y => E.symm y)).contDiffOn).exists_lipschitzOnWith
      one_ne_zero hConv hS
  have hGE : HolderOnWith (Cu*L^(β : ℝ)) β (fun y => gradient u (E.symm y)) S := by
    simpa only [one_mul,mul_one,Function.comp_def] using
      hGrad.comp_holderOnWith hLip.holderOnWith
  obtain ⟨CZ,hZ⟩ := exists_actual_joint_position_holder_on_compact hS hConv
    (fun y => gradient u (E.symm y)) (Cu*L^(β : ℝ)) β hβ1 hGE
  let HP (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    H (E.symm p.1,p.2)
  have hHP : ContDiff ℝ 1 HP := hH.comp
    (((hEi.of_le (by simp)).comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨CH,hSource⟩ := exists_holderOnWith_comp_of_contDiff hS
    (hZ.continuousOn hβ0) hZ hHP
  have hJac : ContDiffOn ℝ (1 : ℕ) (inverseChartJacobianWeight E) E.target :=
    contDiffOn_inverseChartJacobianWeight_of_succ_of_contDiff_one E
      (hE.of_le (by simp)) (hEi.of_le (by simp)) (hEi.of_le (by simp))
  obtain ⟨CJ,hJacH⟩ := exists_holderOnWith_of_contDiffOn hS hConv (hJac.mono hST) hβ1
  obtain ⟨MJ,hMJ⟩ := hS.exists_bound_of_continuousOn (hJacH.continuousOn hβ0)
  obtain ⟨MH,hMH⟩ := hS.exists_bound_of_continuousOn (hSource.continuousOn hβ0)
  let BJ : ℝ≥0 := ⟨max MJ 0,le_max_right _ _⟩
  let BH : ℝ≥0 := ⟨max MH 0,le_max_right _ _⟩
  have hBJ : ∀ x ∈ S,‖inverseChartJacobianWeight E x‖ ≤ (BJ : ℝ) :=
    fun x hx => (hMJ x hx).trans (le_max_left _ _)
  have hBH : ∀ x ∈ S,‖HP (x,gradient u (E.symm x))‖ ≤ (BH : ℝ) :=
    fun x hx => (hMH x hx).trans (le_max_left _ _)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hProduct := holderOnWith_bilinear_of_bounds B S
    (inverseChartJacobianWeight E) (fun x => HP (x,gradient u (E.symm x)))
    CJ CH BJ BH β hJacH hSource hBJ hBH
  refine ⟨‖B‖₊*(BJ*CH+BH*CJ),?_⟩
  simpa only [B,HP,Function.comp_def,ContinuousLinearMap.mul_apply'] using hProduct

end WeightedCalderon.CriticalRegularity
