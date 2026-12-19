module
public import production_contract_full.WeightedGreenSourceStatements
public import OffDiagonalSmoothExtension
/-! Off-diagonal equality and genuine joint local integrability identify the
entire LF distribution. The diagonal is null, without a false pointwise claim
about any convention for kernel values on the diagonal. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon.GreenSource
open scoped ContDiff Distributions ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem kernelDistribution_add_of_off_diagonal {m : ℕ}
    (W : TopologicalSpace.Opens (Space (m+1)))
    (G GB H : Space (m+1) × Space (m+1) → ℝ)
    (hG : LocallyIntegrableOn G ((W : Set (Space (m+1))) ×ˢ W) volume)
    (hGB : LocallyIntegrableOn GB ((W : Set (Space (m+1))) ×ˢ W) volume)
    (hH : ContDiffOn ℝ ∞ H ((W : Set (Space (m+1))) ×ˢ W))
    (hOff : ∀ x∈W,∀ y∈W,x≠y → G (x,y)-GB (x,y)=H (x,y)) :
    kernelDistribution W G=kernelDistribution W GB+kernelDistribution W H := by
  let P := (productDomain W : Set (Space (m+1) × Space (m+1)))
  have hHJoint : LocallyIntegrableOn H P volume :=
    hH.continuousOn.locallyIntegrableOn (W.isOpen.prod W.isOpen).measurableSet
  have hGr : LocallyIntegrableOn G P (volume.restrict P) :=
    hG.mono_measure Measure.restrict_le_self
  have hGBr : LocallyIntegrableOn GB P (volume.restrict P) :=
    hGB.mono_measure Measure.restrict_le_self
  have hHr : LocallyIntegrableOn H P (volume.restrict P) :=
    hHJoint.mono_measure Measure.restrict_le_self
  ext Psi
  change kernelDistribution W G Psi=
    kernelDistribution W GB Psi+kernelDistribution W H Psi
  rw [kernelDistribution,kernelDistribution,kernelDistribution,
    Distribution.ofFun_apply hGr,Distribution.ofFun_apply hGBr,
    Distribution.ofFun_apply hHr]
  have hiGB := Psi.integrable_smul hGBr
  have hiH := Psi.integrable_smul hHr
  rw [←integral_add hiGB hiH]
  apply integral_congr_ae
  have hMem : ∀ᵐ z ∂volume.restrict P,z∈P :=
    ae_restrict_mem (W.isOpen.prod W.isOpen).measurableSet
  have hOffAE : ∀ᵐ z : Space (m+1) × Space (m+1) ∂volume.restrict P,z.1≠z.2 :=
    ae_restrict_of_ae (euclidean_ae_off_diagonal (n := m+1))
  filter_upwards [hMem,hOffAE] with z hz hxy
  have he := hOff z.1 hz.1 z.2 hz.2 hxy
  change Psi z*G z=Psi z*GB z+Psi z*H z
  rw [←he]
  ring

end PalomarPaper
end
