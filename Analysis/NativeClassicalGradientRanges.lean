module
public import NativeC1WeakGradientAgreement
public import NativeFirstFieldGradientIdentity
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Exact Riesz norm transport and actual classical/native first-field
identification on an open upper core. The conditional upper-domain AE identity
retains ONE ambient measure for all later nested balls. No extension across
the boundary or supplied chart-gradient identity is used.
Codex AI; attributed Mathlib Riesz isometry and
native weak-derivative uniqueness are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem norm_gradient_sub_riesz_eq_fderiv_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) (φ : E →L[ℝ] ℝ) :
    ‖gradient f x-(InnerProductSpace.toDual ℝ E).symm φ‖ =
      ‖fderiv ℝ f x-φ‖ := by
  change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)-
    (InnerProductSpace.toDual ℝ E).symm φ‖ = _
  rw [←map_sub]
  exact (InnerProductSpace.toDual ℝ E).symm.norm_map _

theorem actual_native_C1_first_fields_ae_on_open_upper_core
    {n : ℕ} [Fact (0 < n)]
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (vc : EuclideanSpace ℝ (Fin n) → ℝ)
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (hOU : O ⊆ HalfSpace.upper n)
    (hvc : ContDiffOn ℝ 1 vc O)
    (hvcAE : vc =ᵐ[domainMeasure n O]
      wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W)) :
    ∀ i : Fin n, ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n), x ∈ O →
      PDE.partialDeriv i vc x = wkpBaseCoordinateCLM (partialDerivCLM i W) x := by
  have hGradient := native_C1_base_representative_gradient_ae_on_subdomain hO hOU
    (lowerOrderCLM (by omega : 1≤2) W) vc hvc hvcAE
  intro i
  have hFirst : PDE.partialDeriv i vc =ᵐ[domainMeasure n O]
      wkpBaseCoordinateCLM (partialDerivCLM i W) := by
    rw [native_first_field_base_eq_lower_coordinate]
    filter_upwards [hGradient,
      (wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1≤2) W)).filter_mono
        (ae_mono (domainMeasure_le hOU))] with x hg hn
    exact (PDE.gradient_apply_eq_partialDeriv vc x i).symm.trans
      ((congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hg).trans (hn i))
  have hMeasure : (domainMeasure n (HalfSpace.upper n)).restrict O = domainMeasure n O := by
    change (volume.restrict (HalfSpace.upper n)).restrict O = volume.restrict O
    rw [Measure.restrict_restrict hO.measurableSet,inter_eq_left.mpr hOU]
  rw [←hMeasure] at hFirst
  exact (ae_restrict_iff' hO.measurableSet).mp hFirst

end WeightedCalderon.CriticalRegularity
