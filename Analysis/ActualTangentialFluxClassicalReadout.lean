module
public import ActualAppliedDerivativeHolder
public import ActualNativeLocalClassicalGradient
public import ActualNativePositionGradientFlux
/-! Actual joint-flux derivative Holder bounds and genuine native tangential
row readings from the SAME classical tangent scalar. Compactness derives every
operator/vector bound, and native restriction identifies the actual weak tangent
gradient. No normal derivative or normal regularity conclusion is a premise.
Attributed PDEAtlas/Mathlib and project actual chain/Holder proofs reused;
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem exists_actual_joint_flux_tangential_rows_holder {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (O : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hB0 : B 0=0)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hConv : Convex ℝ K)
    (w θ : EuclideanSpace ℝ (Fin n) → ℝ) (Cw Cθ β : ℝ≥0)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hGw : HolderOnWith Cw β (gradient w) K)
    (hGθ : HolderOnWith Cθ β (gradient θ) K)
    (hRange : ∀ y ∈ K,(y,gradient w y) ∈ O) (k : Fin n) :
    ∃ C : ℝ≥0,∀ i : Fin n,HolderOnWith C β (fun y =>
      fderiv ℝ B (y,gradient w y) (EuclideanSpace.single k 1,gradient θ y) i) K := by
  let Z := fun y => (y,gradient w y)
  obtain ⟨CZ,hZ⟩ := exists_actual_joint_position_holder_on_compact hK hConv
    (gradient w) Cw β hβ1 hGw
  obtain ⟨CD,hD⟩ := exists_actual_joint_flux_derivative_holder_on_compact_range
    B hO hB hB0 hK Z CZ β hβ0 hZ hRange
  let V := fun y => (EuclideanSpace.single k (1 : ℝ),gradient θ y)
  have hV : HolderOnWith Cθ β V K := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    change max ‖EuclideanSpace.single k (1 : ℝ)-EuclideanSpace.single k (1 : ℝ)‖
      ‖gradient θ x-gradient θ y‖ ≤ _
    simp only [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    simpa only [dist_eq_norm] using hGθ.dist_le hx hy
  obtain ⟨C,hApplied⟩ := exists_actual_applied_operator_holder_on_compact K hK
    (fun y => fderiv ℝ B (Z y)) V CD Cθ β hβ0 hD hV
  refine ⟨C,?_⟩
  intro i
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  calc
    _ = ‖(fderiv ℝ B (Z x) (V x)-fderiv ℝ B (Z y) (V y)) i‖ := rfl
    _ ≤ ‖fderiv ℝ B (Z x) (V x)-fderiv ℝ B (Z y) (V y)‖ := PiLp.norm_apply_le _ i
    _ ≤ _ := by simpa only [dist_eq_norm] using hApplied.dist_le hx hy

theorem actual_native_tangential_flux_rows_of_classical_tangent {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) (hSΩ : S ⊆ Ω)
    (W : WkpSpaceOn n 2 2 Ω) (Q : Fin n → WkpSpaceOn n 1 2 Ω)
    (B : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ContDiffOn ℝ 1 θ S)
    (k : Fin n)
    (hGrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))=ᵐ[domainMeasure n S] gradient w)
    (hTbase : (wkpBaseCoordinateCLM (partialDerivCLM k W) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n S] θ)
    (hChain : ∀ i,(wkpCoordinateCLM (singleDerivIndex n k) (Q i) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n S] fun y =>
        fderiv ℝ B (y,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y)
          (EuclideanSpace.single k 1,wkpGradientCLM (partialDerivCLM k W) y) i) :
    ∀ i,(wkpCoordinateCLM (singleDerivIndex n k) (Q i) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n S] fun y =>
        fderiv ℝ B (y,gradient w y) (EuclideanSpace.single k 1,gradient θ y) i := by
  have hTGrad := actual_native_local_H1_gradient_of_classical_base hS hSΩ
    (partialDerivCLM k W) θ hθ hTbase
  intro i
  filter_upwards [hChain i,hGrad,hTGrad] with y hy hg ht
  simpa only [hg,ht] using hy

end WeightedCalderon.CriticalRegularity
