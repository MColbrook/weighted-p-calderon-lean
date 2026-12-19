module

public import LocalSobolevScaling

/-!
# Uniform higher regularity with arbitrary local Hk forcing

The forcing is an actual Sobolev graph on the original open domain.
Only a compact interior cutoff is extended, and its scaled extension
norm is proved. No global extension or boundary regularity is assumed.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization.HigherOrderLocalizedCutoff

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem uniformFamily_interior_local_all_orders (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius) (F : WkpSpaceOn n k 2 Ω) (u : H¹(Ω)),
      FamilyWeak W s (wkpBaseCoordinateCLM F) u →
      ∃ U : WkpSpaceOn n (k + 2) 2 univ,
        baseRepresentative U =ᵐ[domainMeasure n univ] (fun x ↦ ψ.toFun x * baseRepresentative u x) ∧
        scaledGraphSum (s : ℝ) U ≤ C * (scaledGraphSum (s : ℝ) F + ‖wkpBaseCoordinateCLM u‖) := by
  obtain ⟨I, hψI⟩ := exists_interiorEstimateGeometry hΩ ψ hψ
  obtain ⟨CL, hCL, hreg⟩ := uniformFamily_interior_all_orders W I.outer_open μ k ψ
    (hψI.trans I.inner_subset)
  let CQ := cutoffForcingScaledConstant n k I.outer
  have hCQ : 0 ≤ CQ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    (compactTopJetSum_nonneg _ _)
  refine ⟨CL * (CQ + 1), mul_nonneg hCL (by linarith), ?_⟩
  intro s F u hu
  let G := extendByCutoff hΩ (subset_univ Ω) I.outer I.outer_support F
  let uN := restrictCLM I.outer_open.measurableSet I.outer_subset u
  have hf := localForcingCutoff_base_eq hΩ I.outer_open.measurableSet I.outer_subset
    I.outer I.outer_support I.outer_one F
  have huN := familyWeak_restrict W s I.outer_open I.outer_subset (wkpBaseCoordinateCLM F) u hu
  rw [← hf] at huN
  obtain ⟨U, hU, hUnorm⟩ := hreg s G uN huN
  have hGN : scaledGraphSum (s : ℝ) G ≤ CQ * scaledGraphSum (s : ℝ) F :=
    scaled_extendByCutoff_le hΩ (s : ℝ) s.property.1.le (s.property.2.trans W.radius_le_one)
      I.outer I.outer_support F
  have huN0 : ‖wkpBaseCoordinateCLM uN‖ ≤ ‖wkpBaseCoordinateCLM u‖ := by
    rw [wkpBaseCoordinateCLM_restrictCLM]
    exact norm_restrictDerivLp_le I.outer_subset _
  have hR : scaledGraphSum (s : ℝ) G + ‖wkpBaseCoordinateCLM uN‖ ≤
      (CQ + 1) * (scaledGraphSum (s : ℝ) F + ‖wkpBaseCoordinateCLM u‖) := by
    have hg := scaledGraphSum_nonneg s.property.1.le F
    have hprod := mul_nonneg hCQ (norm_nonneg (wkpBaseCoordinateCLM u))
    nlinarith only [hGN, huN0, hg, hprod]
  refine ⟨U, hU.trans (cutoff_mul_ae_of_local_ae I.outer_open.measurableSet ψ
    (hψI.trans I.inner_subset) _ _
    (restrictCLM_apply_ae I.outer_open.measurableSet I.outer_subset u (baseIndex n 1))), ?_⟩
  exact hUnorm.trans ((mul_le_mul_of_nonneg_left hR hCL).trans_eq (by ring))

end WeightedCalderon.Friedrichs
