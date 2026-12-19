module

public import ScaledCutoffExtension

/-! Actual local semiclassical row sums and compact forcing extension.
The local graph is arbitrary, with no boundary condition or global extension.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization.HigherOrderLocalizedCutoff

variable {n k : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem scaledGraphSum_restrict_le (hN : MeasurableSet N) (hNΩ : N ⊆ Ω)
    {h : ℝ} (hh : 0 ≤ h) (U : WkpSpaceOn n k 2 Ω) :
    scaledGraphSum h (restrictCLM hN hNΩ U) ≤ scaledGraphSum h U := by
  unfold scaledGraphSum
  apply Finset.sum_le_sum
  intro d hd
  have he : wkpCoordinateCLM d (restrictCLM hN hNΩ U) = restrictDerivLp hNΩ (wkpCoordinateCLM d U) := rfl
  change h ^ d.toList.length * ‖wkpCoordinateCLM d (restrictCLM hN hNΩ U)‖ ≤ _
  rw [he]
  exact mul_le_mul_of_nonneg_left (norm_restrictDerivLp_le hNΩ _) (pow_nonneg hh _)

theorem localForcingCutoff_base_eq (hΩ : IsOpen Ω) (hN : MeasurableSet N) (hNΩ : N ⊆ Ω)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) (hψone : ∀ x ∈ N, ψ.toFun x = 1)
    (F : WkpSpaceOn n k 2 Ω) :
    restrictDerivLp (subset_univ N)
      (wkpBaseCoordinateCLM (extendByCutoff hΩ (subset_univ Ω) ψ hψ F)) =
        restrictDerivLp hNΩ (wkpBaseCoordinateCLM F) := by
  apply Lp.ext
  have hb := ae_mono (domainMeasure_le (subset_univ N))
    (extendByCutoff_base_ae hΩ (subset_univ Ω) ψ hψ F)
  filter_upwards [hb, ae_restrict_mem hN,
    restrictDerivLp_apply_ae (subset_univ N)
      (wkpBaseCoordinateCLM (extendByCutoff hΩ (subset_univ Ω) ψ hψ F)),
    restrictDerivLp_apply_ae hNΩ (wkpBaseCoordinateCLM F)] with x hx hxN hy hz
  rw [hy, hz]
  change baseRepresentative (extendByCutoff hΩ (subset_univ Ω) ψ hψ F) x = baseRepresentative F x
  rw [hx, hψone x hxN, one_mul]

end WeightedCalderon.Friedrichs
