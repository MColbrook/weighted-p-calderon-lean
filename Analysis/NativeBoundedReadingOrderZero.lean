module
public import UniformDistributionCutoffError
public import NativeDistributionRestriction
import Mathlib.Tactic

/-! A true bounded function reading on a compact observation window gives a
DERIVED order-zero LF action budget on that window, with its actual volume.
Both the compact pairing and integrability are constructed. No distribution
order budget or point-source column integrability is assumed.
New assembly: Codex AI; Mathlib Apache-2.0 native tests and
Bochner integration, and root's genuine inclusion identity, are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_supported_test_action_of_reading
    (O Ω : Opens E) (hOΩ : O ≤ Ω) (L : Compacts E)
    (hLO : (L : Set E) ⊆ (O : Set E)) (hLΩ : (L : Set E) ⊆ (Ω : Set E))
    (T : 𝓓'(Ω,ℝ)) (H : E → ℝ) (hH : LocallyIntegrableOn H (O : Set E))
    (hRead : T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O H (volume.restrict (O : Set E)) ⊤)
    (psi : 𝓓_{L}(E,ℝ)) :
    Integrable (fun x => psi x * H x) (volume.restrict (L : Set E)) ∧
      T (TestFunction.ofSupportedIn hLΩ psi) = ∫ x in (L : Set E),psi x * H x := by
  let phi : 𝓓(O,ℝ) := TestFunction.ofSupportedIn hLO psi
  have hInclusion :
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) phi =
        TestFunction.ofSupportedIn hLΩ psi := by
    rw [← enlargeNativeTest_eq_monoCLM hOΩ]
    ext x
    rfl
  have hInt := (hH.integrableOn_compact_subset hLO L.isCompact).continuousOn_mul
    psi.contDiff.continuous.continuousOn L.isCompact
  refine ⟨hInt,?_⟩
  have hHl : LocallyIntegrableOn H (O : Set E) (volume.restrict (O : Set E)) :=
    hH.mono_measure Measure.restrict_le_self
  have hAct := congrArg (fun D : 𝓓'(O,ℝ) => D phi) hRead
  change T ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) phi) = _ at hAct
  rw [hInclusion,Distribution.ofFun_apply hHl] at hAct
  change T (TestFunction.ofSupportedIn hLΩ psi) =
    ∫ x,psi x * H x ∂volume.restrict (O : Set E) at hAct
  have hOutside (x : E) (hx : x ∉ (L : Set E)) : psi x * H x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (psi.tsupport_subset h)),zero_mul]
  have hSet := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (O : Set E)) hOutside
  have hRestrict : (∫ x,psi x * H x ∂volume.restrict (O : Set E)) =
      ∫ x in (L : Set E),psi x * H x := by
    simpa only [Measure.restrict_restrict L.isCompact.measurableSet,
      Set.inter_eq_left.mpr hLO] using hSet.symm
  exact hAct.trans hRestrict

theorem nativeFiniteOrderBound_zero_of_bounded_reading
    (O Ω : Opens E) (hOΩ : O ≤ Ω) (L : Compacts E)
    (hLO : (L : Set E) ⊆ (O : Set E)) (hLΩ : (L : Set E) ⊆ (Ω : Set E))
    (T : 𝓓'(Ω,ℝ)) (H : E → ℝ) (hH : LocallyIntegrableOn H (O : Set E))
    (hRead : T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O H (volume.restrict (O : Set E)) ⊤)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ x ∈ (L : Set E),|H x| ≤ C) :
    0 ≤ C * volume.real (L : Set E) ∧
      nativeFiniteOrderBound Ω L hLΩ 0 T (C * volume.real (L : Set E)) := by
  refine ⟨mul_nonneg hC measureReal_nonneg,?_⟩
  intro psi B hB hJets
  obtain ⟨hInt,hAct⟩ := native_supported_test_action_of_reading
    O Ω hOΩ L hLO hLΩ T H hH hRead psi
  have hPsi (x : E) (hx : x ∈ (L : Set E)) : ‖psi x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using hJets 0 (Nat.le_refl 0) x hx
  rw [hAct]
  calc
    ‖∫ x in (L : Set E),psi x * H x‖ ≤ (B*C) * volume.real (L : Set E) := by
      apply norm_setIntegral_le_of_norm_le_const L.isCompact.measure_lt_top
      intro x hx
      rw [norm_mul]
      exact mul_le_mul (hPsi x hx)
        (by simpa only [Real.norm_eq_abs] using hBound x hx) (norm_nonneg _) hB
    _ = (C * volume.real (L : Set E))*B := by ring

end WeightedCalderon.DistributionRegularity
