module

public import NativeEvenReflectionObservable

/-! Exact band measure and first-row energy under true native H1 reflection.
All integrability is derived from genuine L2 weak rows or actual finite balls.
The band is any Borel subset of the scalar range; no pointwise representative,
measure/energy scaling certificate, PDE or normal trace is supplied.
The exact factor TWO is retained. Codex AI; attributed
native reflection and Mathlib indicator/Bochner calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem nativeEvenH1_band_energy {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R : ℝ)
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) (i : Fin n)
    (T : Set ℝ) (hT : MeasurableSet T) :
    (∫ x in ball P R ∩ {x | wkpBaseCoordinateCLM (nativeEvenH1 U) x ∈ T},
      (wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U) x)^2)=
        2*(∫ x in ball P R ∩ {x | wkpBaseCoordinateCLM U x ∈ T},
          (wkpCoordinateCLM (singleDerivIndex n i) U x)^2
            ∂domainMeasure n (HalfSpace.upper n)) := by
  have hEvent : MeasurableSet {x | wkpBaseCoordinateCLM U x ∈ T} :=
    hT.preimage (Lp.stronglyMeasurable _).measurable
  have hFullEvent : MeasurableSet {x | wkpBaseCoordinateCLM (nativeEvenH1 U) x ∈ T} :=
    hT.preimage (Lp.stronglyMeasurable _).measurable
  have hfi : Integrable (fun x => if wkpBaseCoordinateCLM U x ∈ T then
      (wkpCoordinateCLM (singleDerivIndex n i) U x)^2 else 0)
        (domainMeasure n (HalfSpace.upper n)) := by
    change Integrable ({x | wkpBaseCoordinateCLM U x ∈ T}.indicator
      (fun x => (wkpCoordinateCLM (singleDerivIndex n i) U x)^2)) _
    exact (Lp.memLp (wkpCoordinateCLM (singleDerivIndex n i) U)).integrable_sq.indicator hEvent
  have hf := hfi.indicator (s := ball P R) isOpen_ball.measurableSet
  obtain ⟨_hint,htwo⟩ := native_even_reflected_observable_integral_twice P hP R U i
    (fun t z => if t ∈ T then z^2 else 0) (by intro t z;split_ifs <;> ring) hf
  change (∫ x in ball P R,{x | wkpBaseCoordinateCLM (nativeEvenH1 U) x ∈ T}.indicator
      (fun x => (wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U) x)^2) x)=
    2*(∫ x in ball P R,{x | wkpBaseCoordinateCLM U x ∈ T}.indicator
      (fun x => (wkpCoordinateCLM (singleDerivIndex n i) U x)^2) x
        ∂domainMeasure n (HalfSpace.upper n)) at htwo
  rw [setIntegral_indicator hFullEvent,setIntegral_indicator hEvent] at htwo
  exact htwo

theorem nativeEvenH1_band_measure {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R : ℝ)
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (T : Set ℝ) (hT : MeasurableSet T) :
    volume.real (ball P R ∩ {x | wkpBaseCoordinateCLM (nativeEvenH1 U) x ∈ T})=
      2*(domainMeasure n (HalfSpace.upper n)).real
        (ball P R ∩ {x | wkpBaseCoordinateCLM U x ∈ T}) := by
  let μ0 := domainMeasure n (HalfSpace.upper n)
  let E := ball P R ∩ {x | wkpBaseCoordinateCLM U x ∈ T}
  have hEvent : MeasurableSet {x | wkpBaseCoordinateCLM U x ∈ T} :=
    hT.preimage (Lp.stronglyMeasurable _).measurable
  have hFullEvent : MeasurableSet {x | wkpBaseCoordinateCLM (nativeEvenH1 U) x ∈ T} :=
    hT.preimage (Lp.stronglyMeasurable _).measurable
  have hE : MeasurableSet E := isOpen_ball.measurableSet.inter hEvent
  have hfin : μ0 E ≠ ⊤ := by
    apply ne_of_lt
    calc
      μ0 E ≤ volume E := Measure.restrict_apply_le _ _
      _ ≤ volume (ball P R) := measure_mono inter_subset_left
      _ < ⊤ := measure_ball_lt_top
  letI : IsFiniteMeasure (μ0.restrict E) := isFiniteMeasure_restrict.mpr hfin
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) E μ0 :=
    integrable_const 1
  have hfeq : (ball P R).indicator (fun x =>
      if wkpBaseCoordinateCLM U x ∈ T then (1 : ℝ) else 0)=E.indicator (fun _ => 1) := by
    funext x
    by_cases hb : x ∈ ball P R <;> by_cases ht : wkpBaseCoordinateCLM U x ∈ T <;>
      simp only [E,Set.indicator,mem_inter_iff,mem_setOf_eq,hb,ht,true_and,false_and,
        and_true,and_false,ite_true,ite_false]
  have hf : Integrable ((ball P R).indicator (fun x =>
      if wkpBaseCoordinateCLM U x ∈ T then (1 : ℝ) else 0)) μ0 := by
    rw [hfeq]
    exact hconst.integrable_indicator hE
  obtain ⟨_hint,htwo⟩ := native_even_reflected_observable_integral_twice
    P hP R U (PDE.Common.lastIndex (n := n))
    (fun t _ => if t ∈ T then (1 : ℝ) else 0) (by intros;rfl) hf
  change (∫ x in ball P R,{x | wkpBaseCoordinateCLM (nativeEvenH1 U) x ∈ T}.indicator
      (fun _ => (1 : ℝ)) x)=
    2*(∫ x in ball P R,{x | wkpBaseCoordinateCLM U x ∈ T}.indicator
      (fun _ => (1 : ℝ)) x ∂μ0) at htwo
  rw [setIntegral_indicator hFullEvent,setIntegral_indicator hEvent] at htwo
  simpa only [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] using htwo

end WeightedCalderon.CriticalRegularity
