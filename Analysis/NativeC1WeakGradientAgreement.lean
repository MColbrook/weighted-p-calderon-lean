module

public import PDE.Spaces.Sobolev.Calculus.Differentiation.ClassicalHigherOrder
public import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction
public import NativeFirstFieldGradientIdentity
public import ChartClassicalDatum

/-! Actual C1 representatives of a native Sobolev base have its SAME actual
weak gradient on an open set. True classical and native weak derivatives are
compared by weak uniqueness, including restriction to a genuine subdomain.
Adapted from PDEAtlas GraphSpace/Representatives/WholeSpaceClass.lean
5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0, and the accepted
SobolevClassicalRepresentative proof. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem native_C1_base_representative_gradient_ae {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (U : WkpSpaceOn n 1 2 O) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiffOn ℝ 1 f O)
    (hrep : f =ᵐ[domainMeasure n O] wkpBaseCoordinateCLM U) :
    gradient f =ᵐ[domainMeasure n O] wkpGradientCLM U := by
  have hcoord (i : Fin n) :
      PDE.partialDeriv i f =ᵐ[domainMeasure n O]
        wkpCoordinateCLM (singleDerivIndex n i) U := by
    have hweak := IsWkpOn.hasWeakDerivativeOn_list U.property [i] (by simp)
    have hclass : HasWeakDerivativeOn O [i] f (PDE.iteratedPartialDeriv [i] f) :=
      hasWeakDerivativeOn_iteratedPartialDeriv_of_contDiffOn hO hf [i] (by simp)
    have hbase : (U : WkpAmbientOn n 1 2 O) (baseIndex n 1) =ᵐ[domainMeasure n O] f := by
      simpa only [wkpBaseCoordinateCLM_apply] using hrep.symm
    have hid := hclass.unique_ae hO (hweak.congr_ae hbase Filter.EventuallyEq.rfl)
    simpa only [PDE.iteratedPartialDeriv,wkpCoordinateCLM_apply,singleDerivIndex] using hid
  filter_upwards [ae_all_iff.mpr hcoord,wkpGradientCLM_apply_ae U] with x hc hg
  apply PiLp.ext
  intro i
  rw [hg i]
  exact (PDE.gradient_apply_eq_partialDeriv f x i).trans (hc i)

theorem native_C1_base_representative_gradient_ae_on_subdomain {n : ℕ}
    {Ω O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiffOn ℝ 1 f O)
    (hrep : f =ᵐ[domainMeasure n O] wkpBaseCoordinateCLM U) :
    gradient f =ᵐ[domainMeasure n O] wkpGradientCLM U := by
  let V := restrictCLM hO.measurableSet hOΩ U
  have hBase : f =ᵐ[domainMeasure n O] wkpBaseCoordinateCLM V := by
    exact hrep.trans (restrictCLM_apply_ae hO.measurableSet hOΩ U (baseIndex n 1)).symm
  exact (native_C1_base_representative_gradient_ae hO V f hf hBase).trans
    (wkpGradientCLM_restrictCLM_ae hO.measurableSet hOΩ U)

end WeightedCalderon.CriticalRegularity
