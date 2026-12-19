module

public import NativeComponentNormalization
public import NativeSuperlevelRestriction

/-!
# True superlevel transfer between component and vector normalization

The actual maximum component amplitude and vector L-infinity amplitude
satisfy the proved sqrt(n) comparison. A positive signed-component
superlevel normalized by the maximum therefore lies in the lower
relative vector-normalized superlevel t/sqrt(n). Both level sets use
actual native Sobolev representatives and actual affine graph operations.
No normalized-state or matching certificate is supplied.
Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_sqrt_card_ge_one {n : ℕ} [Fact (0 < n)] :
    1 ≤ Real.sqrt (n : ℝ) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Fact.out : 0 < n)
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  have hp := Real.sqrt_nonneg (n : ℝ)
  nlinarith

theorem native_component_superlevel_to_vector_superlevel
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (domainMeasure n Ω)]
    [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (W : WkpSpaceOn n 2 2 Ω)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n Ω))
    (hM : 0 < nativeMaximumComponentAmplitude (domainMeasure n Ω) Q)
    (s t : ℝ) (ht : 0 ≤ t) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,
      0 < wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n Ω) Q) •
        partialDerivCLM i W-wkpConstant t) x →
      0 < wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM i W-
        wkpConstant (t/Real.sqrt (n : ℝ))) x := by
  let M := nativeMaximumComponentAmplitude (domainMeasure n Ω) Q
  have hμ : 0 < ‖Q‖ := hM.trans_le (native_maximum_component_amplitude_le_vector (domainMeasure n Ω) Q)
  have hr : 0 < Real.sqrt (n : ℝ) := zero_lt_one.trans_le native_sqrt_card_ge_one
  have hscale : (t/Real.sqrt (n : ℝ))*‖Q‖ ≤ t*M := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hr).mpr
    have hb := mul_le_mul_of_nonneg_left
      (native_vector_norm_le_sqrt_card_maximum_component (domainMeasure n Ω) Q) ht
    dsimp only [M]
    nlinarith only [hb]
  filter_upwards [native_shifted_base_ae ((s/M) • partialDerivCLM i W) t,
    native_shifted_base_ae ((s/‖Q‖) • partialDerivCLM i W) (t/Real.sqrt (n : ℝ)),
    native_state_smul_base_ae (partialDerivCLM i W) (s/M),
    native_state_smul_base_ae (partialDerivCLM i W) (s/‖Q‖)] with x hnew hold hnewbase holdbase hpos
  rw [hnew,hnewbase] at hpos
  have hnewdiv : t < (s*wkpBaseCoordinateCLM (partialDerivCLM i W) x)/M := by
    calc
      t < (s/M)*wkpBaseCoordinateCLM (partialDerivCLM i W) x := by linarith
      _ = _ := by ring
  have hmul := (lt_div_iff₀ hM).mp hnewdiv
  have hvecdiv : t/Real.sqrt (n : ℝ) <
      (s*wkpBaseCoordinateCLM (partialDerivCLM i W) x)/‖Q‖ :=
    (lt_div_iff₀ hμ).mpr (hscale.trans_lt hmul)
  rw [hold,holdbase]
  have heq : (s/‖Q‖)*wkpBaseCoordinateCLM (partialDerivCLM i W) x =
      (s*wkpBaseCoordinateCLM (partialDerivCLM i W) x)/‖Q‖ := by ring
  rw [heq]
  linarith


end WeightedCalderon.CriticalRegularity
