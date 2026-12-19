module

public import PDE.Hyperbolic.NonlinearWave.Cauchy.Regularity.Classical.Persistence.Interpolation
public import PDE.Spaces.Sobolev.Inequalities.GagliardoNirenberg.TensorNorm
public import CompactSmoothSobolevBounds

/-!
# Homogeneous interpolation for the paper's quadratic composition argument

This derives the multiplicative endpoint factors from PDEAtlas's proved
geometrically scaled interpolation, by choosing the scale (H/B)^(1/k).
The input budgets B,H are positive upper bounds for the actual L-infinity
and Sobolev norms; no interpolation estimate is a hypothesis.
This is the positive-budget form of source equation (nc-9.6a).

Reused proofs: PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, Interpolation and TensorNorm.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open PDE.Hyperbolic.NonlinearWave.Cauchy
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n : ℕ} [NeZero n]

/-- Actual smooth graph coordinates, adapted from the attributed PDEAtlas
General.SmoothBounds proof, without importing unrelated wave evolution. -/
theorem lpNorm_iteratedPartialDeriv_le_actual_smoothGraph {k : ℕ}
    {u : ℝ^n → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (α : List (Fin n)) (hα : α.length ≤ k) :
    lpNorm (PDE.iteratedPartialDeriv α u) 2 volume ≤
      ‖mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu hc‖ := by
  have h := PiLp.norm_apply_le
    (mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu hc).val
      (derivIndexOfList α hα)
  rw [norm_mkWkpSpaceOnOfContDiff_coordinate_eq_eLpNorm_toReal] at h
  rw [SobolevSpace.iteratedPartialDeriv_congr_perm_smooth hu
    (derivIndexOfList_toList_perm α hα)] at h
  simpa only [domainMeasure, Measure.restrict_univ, toReal_eLpNorm,
    Submodule.norm_coe] using h

set_option maxHeartbeats 600000 in
theorem exists_homogeneous_smooth_derivative_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ^n → ℝ)
      (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
      (B H : ℝ), 0 < B → 0 < H →
      lpNorm u ∞ volume ≤ B →
      ‖mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu huc‖ ≤ H →
      ∀ α : List (Fin n), α.length ≤ k →
        lpNorm (PDE.iteratedPartialDeriv α u) (derivativeExponent k α.length) volume ≤
          C * B ^ (1 - (α.length : ℝ) / k) * H ^ ((α.length : ℝ) / k) := by
  obtain ⟨A, hA, hscale⟩ := exists_constant_scaled_derivative n k
  refine ⟨2 * A, by linarith, ?_⟩
  intro u hu huc B H hB hH hbase hgraph α hα
  let r : ℝ := (H / B) ^ ((k : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hH hB) _
  have hrk : r ^ k = H / B :=
    Real.rpow_inv_natCast_pow (div_nonneg hH.le hB.le) hk.ne'
  have htop : maxDerivativeLpNorm k k u ≤ H := by
    apply Finset.sup'_le
    intro β _
    rw [derivativeExponent_self hk]
    exact (lpNorm_iteratedPartialDeriv_le_actual_smoothGraph hu huc
      (List.ofFn β) (by simp)).trans hgraph
  have hquot : maxDerivativeLpNorm k k u / r ^ k ≤ B := by
    rw [hrk]
    apply (div_le_iff₀ (div_pos hH hB)).mpr
    have he : B * (H / B) = H := by field_simp
    rwa [he]
  have hder := hscale u (hu.of_le (by simp)) huc r hr α hα
  have hb : lpNorm (PDE.iteratedPartialDeriv α u)
      (derivativeExponent k α.length) volume ≤ A * (B + B) * r ^ α.length :=
    hder.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hbase hquot) (by linarith))
        (pow_nonneg hr.le _))
  have hrα : r ^ α.length = (H / B) ^ ((α.length : ℝ) / k) := by
    rw [← Real.rpow_natCast]
    dsimp [r]
    rw [← Real.rpow_mul (div_nonneg hH.le hB.le)]
    congr 1
    ring
  have hpower : B * (H / B) ^ ((α.length : ℝ) / k) =
      B ^ (1 - (α.length : ℝ) / k) * H ^ ((α.length : ℝ) / k) := by
    rw [Real.div_rpow hH.le hB.le, Real.rpow_sub hB, Real.rpow_one]
    ring
  calc
    _ ≤ A * (B + B) * r ^ α.length := hb
    _ = (2 * A) * (B * (H / B) ^ ((α.length : ℝ) / k)) := by rw [hrα]; ring
    _ = _ := by rw [hpower]; ring


end

end WeightedCalderon.Nonlinear
