module
public import ActualNativeClassicalFiniteJets
/-! Actual lower classical regularity identifies all available native rows
below that order, even if the native graph has extra derivatives. This is
a weak uniqueness consequence, not a higher classical regularity premise.
Codex AI; PDEAtlas native lower-order maps and actual classical weak
derivative uniqueness are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_classical_reading_below_order
    {n r m : ℕ} {p : ENNReal} [Fact (1≤p)]
    {Ω S : Set (ℝ^n)} (hS : IsOpen S) (hSΩ : S⊆Ω)
    (hrm : r≤m) (U : W^{m,p}(Ω)) (f : ℝ^n→ℝ)
    (hf : ContDiff ℝ r f)
    (hBase : (wkpBaseCoordinateCLM U : ℝ^n→ℝ)=ᵐ[domainMeasure n S] f)
    (α : DerivIndex n r) :
    (wkpCoordinateCLM (DerivIndex.castOrder hrm α) U : ℝ^n→ℝ)
      =ᵐ[domainMeasure n S]
        fun x => PDE.iteratedPartialDeriv (n := n) α.toList f x := by
  let V := lowerOrderCLM (n := n) (k := r) (m := m) (p := p) (Ω := Ω) hrm U
  have hVB : wkpBaseCoordinateCLM V=wkpBaseCoordinateCLM U := by
    simp only [V,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_baseIndex]
  have hCond : ∀ᵐ x ∂domainMeasure n Ω,x∈S → wkpBaseCoordinateCLM V x=f x := by
    have hRead : (wkpBaseCoordinateCLM V : ℝ^n→ℝ)=ᵐ[domainMeasure n S] f := by
      rw [hVB]
      exact hBase
    exact ae_restrict_of_ae ((ae_restrict_iff' hS.measurableSet).mp hRead)
  simpa only [V,wkpCoordinateCLM_apply,lowerOrderCLM_apply] using
    actual_native_classical_finite_jet_reading_on_open_room hS hSΩ V f hf hCond α

theorem actual_native_first_classical_reading_below_order
    {n r m : ℕ} {p : ENNReal} [Fact (1≤p)]
    {Ω S : Set (ℝ^n)} (hS : IsOpen S) (hSΩ : S⊆Ω)
    (hr : 0<r) (hrm : r≤m) (U : W^{m,p}(Ω)) (f : ℝ^n→ℝ)
    (hf : ContDiff ℝ r f)
    (hBase : (wkpBaseCoordinateCLM U : ℝ^n→ℝ)=ᵐ[domainMeasure n S] f)
    (i : Fin n) :
    (wkpCoordinateCLM (firstDerivIndex n m (by omega) i) U : ℝ^n→ℝ)
      =ᵐ[domainMeasure n S] PDE.partialDeriv i f := by
  simpa only [DerivIndex.castOrder_firstDerivIndex,firstDerivIndex_toList,
    PDE.iteratedPartialDeriv] using
    actual_native_classical_reading_below_order hS hSΩ hrm U f hf hBase
      (firstDerivIndex n r hr i)

end WeightedCalderon.CriticalRegularity
