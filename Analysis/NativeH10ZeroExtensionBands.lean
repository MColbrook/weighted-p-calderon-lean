module

public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.ExtensionByZero
public import NativeEvenReflectionBands

/-! Exact native H10 zero-extension observables and level-band energies.
The actual zero-extension CLM is used only as a function/weak graph.
Literal zero exterior representatives give integral and band-measure
identities, with NO extended or reflected PDE. Borel bands excluding
zero have exactly the original level measure; squared weak-row energies
have the exact identity for every Borel band. This supports the true
boundary exterior-density step without a gradient trace-continuity
certificate. Reuse: PDEAtlas Team Apache-2.0 native zero extension,
immutable 5667695a5658fd715b2b0066e961f33fe056b258, and Mathlib indicator/
Bochner calculus. New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.ZeroTrace
open scoped ENNReal NNReal InnerProductSpace Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

def nativeZeroH10 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (U : H10SpaceOn n Ω) : WkpSpaceOn n 1 2 Set.univ :=
  zeroExtendH10 hΩ U

theorem nativeZeroH10_coordinate_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (U : H10SpaceOn n Ω) (a : DerivIndex n 1) :
    (wkpCoordinateCLM a (nativeZeroH10 hΩ U) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] Ω.indicator (wkpCoordinateCLM a U.val) := by
  simpa only [nativeZeroH10,wkpCoordinateCLM_apply] using
    zeroExtendH10_coordinate_apply_ae hΩ U a

theorem native_zero_H10_observable_integral {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (U : H10SpaceOn n Ω) (i : Fin n)
    (B : Set (EuclideanSpace ℝ (Fin n))) (hB : MeasurableSet B)
    (F : ℝ → ℝ → ℝ) (hF : F 0 0=0) :
    (∫ x in B,F (wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x)
      (wkpCoordinateCLM (singleDerivIndex n i) (nativeZeroH10 hΩ U) x))=
      ∫ x in B,F (wkpBaseCoordinateCLM U.val x)
        (wkpCoordinateCLM (singleDerivIndex n i) U.val x) ∂domainMeasure n Ω := by
  have ho : (fun x => F (wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x)
      (wkpCoordinateCLM (singleDerivIndex n i) (nativeZeroH10 hΩ U) x))
      =ᵐ[volume] Ω.indicator (fun x => F (wkpBaseCoordinateCLM U.val x)
        (wkpCoordinateCLM (singleDerivIndex n i) U.val x)) := by
    filter_upwards [nativeZeroH10_coordinate_ae hΩ U (baseIndex n 1),
      nativeZeroH10_coordinate_ae hΩ U (singleDerivIndex n i)] with x hb hd
    change wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x=
      Ω.indicator (wkpBaseCoordinateCLM U.val) x at hb
    rw [hb,hd]
    by_cases hx : x ∈ Ω
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx,hF]
  calc
    _ = ∫ x in B,Ω.indicator (fun x => F (wkpBaseCoordinateCLM U.val x)
        (wkpCoordinateCLM (singleDerivIndex n i) U.val x)) x :=
      integral_congr_ae (ho.filter_mono (ae_mono Measure.restrict_le_self))
    _ = ∫ x in B ∩ Ω,F (wkpBaseCoordinateCLM U.val x)
        (wkpCoordinateCLM (singleDerivIndex n i) U.val x) :=
      setIntegral_indicator hΩ
    _ = _ := by
      simp only [domainMeasure,Measure.restrict_restrict hB,inter_comm]

theorem nativeZeroH10_band_energy {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (U : H10SpaceOn n Ω) (i : Fin n)
    (B : Set (EuclideanSpace ℝ (Fin n))) (hB : MeasurableSet B)
    (T : Set ℝ) (hT : MeasurableSet T) :
    (∫ x in B ∩ {x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ∈ T},
      (wkpCoordinateCLM (singleDerivIndex n i) (nativeZeroH10 hΩ U) x)^2)=
      ∫ x in B ∩ {x | wkpBaseCoordinateCLM U.val x ∈ T},
        (wkpCoordinateCLM (singleDerivIndex n i) U.val x)^2 ∂domainMeasure n Ω := by
  have hfull : MeasurableSet {x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ∈ T} :=
    hT.preimage (Lp.stronglyMeasurable _).measurable
  have hpart : MeasurableSet {x | wkpBaseCoordinateCLM U.val x ∈ T} :=
    hT.preimage (Lp.stronglyMeasurable _).measurable
  have hh := native_zero_H10_observable_integral hΩ U i B hB
    (fun t z => if t ∈ T then z^2 else 0) (by split_ifs <;> ring)
  change (∫ x in B,{x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ∈ T}.indicator
      (fun x => (wkpCoordinateCLM (singleDerivIndex n i) (nativeZeroH10 hΩ U) x)^2) x)=
    ∫ x in B,{x | wkpBaseCoordinateCLM U.val x ∈ T}.indicator
      (fun x => (wkpCoordinateCLM (singleDerivIndex n i) U.val x)^2) x ∂domainMeasure n Ω at hh
  rw [setIntegral_indicator hfull,setIntegral_indicator hpart] at hh
  exact hh

theorem nativeZeroH10_band_measure {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (U : H10SpaceOn n Ω)
    (B : Set (EuclideanSpace ℝ (Fin n))) (hB : MeasurableSet B)
    (T : Set ℝ) (hT : MeasurableSet T) (hT0 : (0 : ℝ) ∉ T) :
    volume.real (B ∩ {x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ∈ T})=
      (domainMeasure n Ω).real (B ∩ {x | wkpBaseCoordinateCLM U.val x ∈ T}) := by
  have hfull : MeasurableSet {x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ∈ T} :=
    hT.preimage (Lp.stronglyMeasurable _).measurable
  have hpart : MeasurableSet {x | wkpBaseCoordinateCLM U.val x ∈ T} :=
    hT.preimage (Lp.stronglyMeasurable _).measurable
  have hh := native_zero_H10_observable_integral hΩ U (PDE.Common.lastIndex (n := n)) B hB
    (fun t _ => if t ∈ T then (1 : ℝ) else 0) (by simp only [hT0,ite_false])
  change (∫ x in B,{x | wkpBaseCoordinateCLM (nativeZeroH10 hΩ U) x ∈ T}.indicator
      (fun _ => (1 : ℝ)) x)=
    ∫ x in B,{x | wkpBaseCoordinateCLM U.val x ∈ T}.indicator
      (fun _ => (1 : ℝ)) x ∂domainMeasure n Ω at hh
  rw [setIntegral_indicator hfull,setIntegral_indicator hpart] at hh
  simpa only [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] using hh

end WeightedCalderon.CriticalRegularity
