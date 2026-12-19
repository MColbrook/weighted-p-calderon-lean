module
public import NativeComponentSuperlevel

/-! Actual lower-set measure transfer for the TWO true normalizations.
The proved maximum-to-vector superlevel implication is contraposed at a
nonnegative level. The inequality is between literal native representatives
with the same W/Q and actual measure restriction. This retains the sqrt(n)
factor and allows a Euclidean-gradient lower branch to feed a true component
amplitude contraction. Reuse: NativeComponentSuperlevel and Mathlib measure
monotonicity; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem native_vector_component_lower_measure_le_maximum_level
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (domainMeasure n Ω)]
    [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hν : ν ≤ domainMeasure n Ω)
    (W : WkpSpaceOn n 2 2 Ω)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n Ω))
    (hM : 0 < nativeMaximumComponentAmplitude (domainMeasure n Ω) Q)
    (s t : ℝ) (ht : 0 ≤ t) (i : Fin n) :
    ν.real {x | wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM i W) x <
      t/Real.sqrt (n : ℝ)} ≤
    ν.real {x | wkpBaseCoordinateCLM
      ((s/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) • partialDerivCLM i W) x ≤ t} := by
  have hTransfer := (native_component_superlevel_to_vector_superlevel W Q hM s t ht i).filter_mono
    (ae_mono hν)
  have hMaxRep := (native_shifted_base_ae
    ((s/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) • partialDerivCLM i W) t).filter_mono
    (ae_mono hν)
  have hVecRep := (native_shifted_base_ae ((s/‖Q‖) • partialDerivCLM i W)
    (t/Real.sqrt (n : ℝ))).filter_mono (ae_mono hν)
  have hImp : ∀ᵐ x ∂ν, wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM i W) x <
      t/Real.sqrt (n : ℝ) → wkpBaseCoordinateCLM
        ((s/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) • partialDerivCLM i W) x ≤ t := by
    filter_upwards [hTransfer,hMaxRep,hVecRep] with x hx hm hv hlow
    by_contra hnot
    have hpos : 0 < wkpBaseCoordinateCLM
        ((s/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) •
          partialDerivCLM i W-wkpConstant t) x := by
      rw [hm]
      exact sub_pos.mpr (lt_of_not_ge hnot)
    have hvec := hx hpos
    rw [hv] at hvec
    exact (not_lt_of_ge (le_of_lt hlow)) (sub_pos.mp hvec)
  exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hImp)

end WeightedCalderon.CriticalRegularity
