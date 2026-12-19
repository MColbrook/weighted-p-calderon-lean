module
public import UniformOuterHolderGradient
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.Bounds
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.Quadratic
import Mathlib.Tactic

/-! Actual pointwise error is controlled by local Holder variation and the
true L2 mean error on the SAME positive-volume ball. This is finite-cell
quadratic comparison and genuine averaging, not a chosen good-point or
Lebesgue differentiation hypothesis. Mathlib/PDEAtlas proofs attributed.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
open PDE.Elliptic.Regularity.Campanato
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem actual_point_error_sq_le_holder_and_meanSquare
    {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (hG : MemLp G 2 (volume.restrict (ball x R))) {C a : ℝ≥0}
    (hHolder : HolderOnWith C a G (ball x R))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (c : ℝ) :
    ‖G x-c‖^2 ≤ 2*((C : ℝ)*r^(a : ℝ))^2+
      2*(⨍ y in ball x r,‖G y-c‖^2) := by
  have hs0 : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hsFinite : volume (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr hsFinite
  have hSmall : MemLp G 2 (volume.restrict (ball x r)) :=
    hG.mono_measure (Measure.restrict_mono (ball_subset_ball hrR) le_rfl)
  have hInt : IntegrableOn (fun y => ‖G x-G y‖^2) (ball x r) volume :=
    ((memLp_const (G x)).sub hSmall).norm.integrable_sq
  have hOsc : (⨍ y in ball x r,‖G x-G y‖^2) ≤ ((C : ℝ)*r^(a : ℝ))^2 := by
    apply setAverage_le_of_ae_bound hs0 hsFinite hInt
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hyR : y ∈ ball x R := ball_subset_ball hrR hy
    have hd : dist x y ≤ r := by
      simpa only [dist_comm] using (mem_ball.mp hy).le
    have hh : ‖G x-G y‖ ≤ (C : ℝ)*r^(a : ℝ) := by
      have hFirst := hHolder.dist_le (mem_ball_self hR) hyR
      have hSecond := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hd a.coe_nonneg) C.coe_nonneg
      have hFirstNorm : ‖G x-G y‖ ≤ (C : ℝ)*dist x y^(a : ℝ) := by
        simpa only [dist_eq_norm] using hFirst
      exact hFirstNorm.trans hSecond
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hSplit := setAverage_norm_sub_sq_le
    (μ := volume) (s := ball x r) (f := fun _ => G x) (g := G)
    (memLp_const (G x)) hSmall c
  rw [setAverage_const hs0 hsFinite] at hSplit
  exact hSplit.trans (add_le_add (mul_le_mul_of_nonneg_left hOsc (by norm_num)) le_rfl)

end WeightedCalderon.CriticalRegularity
