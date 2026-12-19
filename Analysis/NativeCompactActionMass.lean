module
public import LocalNativeTestMultiplier
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Literal native function-distribution actions are controlled by actual
compact L1 mass and test suprema. Codex AI, generalizing the
attributed metric-specific action proof without an operator hypothesis. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_ofFun_action_compact_mass_bound
    (Ω : Opens E) (H : E → ℝ)
    (hH : LocallyIntegrableOn H (Ω : Set E))
    (phi : 𝓓(Ω,ℝ)) (K : Set E) (hK : IsCompact K)
    (hKΩ : K⊆(Ω : Set E)) (hSupport : tsupport (phi : E → ℝ)⊆K)
    (D : ℝ) (hD : 0≤D) (hPhi : ∀ x∈K,|phi x|≤D) :
    ‖Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤ phi‖≤
      D*(∫ x in K,|H x|) := by
  have hzero (x : E) (hx : x∉K) : phi x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hSupport h))
  have hHK : IntegrableOn H K := hH.integrableOn_compact_subset hKΩ hK
  have hInt : IntegrableOn (fun x => H x*phi x) K :=
    hHK.mul_continuousOn phi.contDiff.continuous.continuousOn hK
  have hIeq :
      Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤ phi =
        ∫ x in K,H x*phi x := by
    rw [Distribution.ofFun_apply (hH.mono_measure Measure.restrict_le_self)]
    change (∫ x in (Ω : Set E),phi x*H x)=_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hzero x (fun h => hx (hKΩ h)),zero_mul])]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (fun x hx => by rw [hzero x hx,zero_mul])]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [hIeq]
  have hDInt : IntegrableOn (fun x => D*|H x|) K := by
    simpa only [IntegrableOn,Real.norm_eq_abs] using hHK.norm.const_mul D
  calc
    ‖∫ x in K,H x*phi x‖≤∫ x in K,‖H x*phi x‖ := norm_integral_le_integral_norm _
    _ ≤∫ x in K,D*|H x| := by
      apply integral_mono_ae hInt.norm hDInt
      filter_upwards [self_mem_ae_restrict hK.measurableSet] with x hx
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hPhi x hx) (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ =D*(∫ x in K,|H x|) := integral_const_mul _ _

end WeightedCalderon.DistributionRegularity
