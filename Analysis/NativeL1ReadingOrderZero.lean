module
public import NativeBoundedReadingOrderZero
import Mathlib.Tactic
/-! Actual compact L1 mass gives a genuine order-zero native distribution budget.
The compact test pairing and its integrability are derived from the SAME
locally integrable reading. Reuse attributed native supported-test action,
Mathlib Bochner norm domination and actual LF test seminorms.
New assembly Codex AI; Mathlib Apache-2.0. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeFiniteOrderBound_zero_of_L1_reading
    (O Ω : Opens E) (hOΩ : O≤Ω) (L : Compacts E)
    (hLO : (L : Set E)⊆(O : Set E)) (hLΩ : (L : Set E)⊆(Ω : Set E))
    (T : 𝓓'(Ω,ℝ)) (H : E → ℝ) (hH : LocallyIntegrableOn H (O : Set E))
    (hRead : T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ))=
      Distribution.ofFun O H (volume.restrict (O : Set E)) ⊤)
    (M : ℝ) (hM : 0≤M) (hMass : (∫ x in (L : Set E),‖H x‖)≤M) :
    nativeFiniteOrderBound Ω L hLΩ 0 T M := by
  intro psi B hB hJets
  obtain ⟨hInt,hAct⟩ := native_supported_test_action_of_reading
    O Ω hOΩ L hLO hLΩ T H hH hRead psi
  have hHI := hH.integrableOn_compact_subset hLO L.isCompact
  have hPsi (x : E) (hx : x∈(L : Set E)) : ‖psi x‖≤B := by
    simpa only [norm_iteratedFDeriv_zero] using hJets 0 (Nat.le_refl 0) x hx
  rw [hAct]
  calc
    _ ≤ ∫ x in (L : Set E),‖psi x*H x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in (L : Set E),B*‖H x‖ := by
      apply integral_mono_ae hInt.norm (hHI.norm.const_mul B)
      filter_upwards [ae_restrict_mem L.isCompact.measurableSet] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hPsi x hx) (norm_nonneg _)
    _ = B*(∫ x in (L : Set E),‖H x‖) := integral_const_mul _ _
    _ ≤ B*M := mul_le_mul_of_nonneg_left hMass hB
    _ = M*B := by ring

end WeightedCalderon.DistributionRegularity
