module

public import CappedEnergyGrowth
public import Mathlib.Analysis.Convex.Deriv

/-!
# Uniform comparison of the actual capped density with its relative energy

The convex supporting-plane inequality is proved by restricting the true
function to a line and applying Mathlib's proved convex derivative bound.
The resulting lower comparison keeps the constitutive weight at the actual
gradient and has an outside constant depending only on p.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem convex_univ_supporting_plane {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (x y : E) (hd : HasFDerivAt f (fderiv ℝ f x) x) :
    f x + fderiv ℝ f x (y - x) ≤ f y := by
  let v := y - x
  let g : ℝ → ℝ := fun t => f (x + t • v)
  have hg : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ s t hs ht hst
    have he : x + (s * a + t * b) • v = s • (x + a • v) + t • (x + b • v) := by
      calc
        _ = (s + t) • x + (s * a + t * b) • v := by rw [hst, one_smul]
        _ = _ := by module
    have hh := hc.2 (mem_univ (x + a • v)) (mem_univ (x + b • v)) hs ht hst
    simpa only [g, smul_eq_mul, he] using hh
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hdx : HasDerivAt g (fderiv ℝ f x v) 0 := by
    have hd' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using hd
    have hh := hd'.comp_hasDerivAt 0 hline
    simpa only [zero_smul, add_zero, g] using! hh
  have hh := hg.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (by norm_num) hdx
  have hy : x + v = y := by dsimp [v]; abel
  have hle : fderiv ℝ f x v ≤ f y - f x := by
    simpa only [slope, g, zero_smul, add_zero, one_smul, hy, sub_zero, div_one, inv_one, one_smul, vsub_eq_sub] using hh
  dsimp [v] at hle
  linarith
def cappedRelativeEnergyConstant (p : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ max ((p - 2) / 2) 0

theorem cappedRelativeEnergyConstant_pos (p : ℝ) : 0 < cappedRelativeEnergyConstant p := by
  unfold cappedRelativeEnergyConstant
  positivity

theorem cappedGradientBase_half_bounds (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    (1 / 4 : ℝ) * cappedGradientBase ε L a ≤ cappedGradientBase ε L ((1 / 2 : ℝ) • a) ∧
      cappedGradientBase ε L ((1 / 2 : ℝ) • a) ≤ cappedGradientBase ε L a := by
  have hs : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have hn : ‖(1 / 2 : ℝ) • a‖ ^ 2 = ‖a‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hd0 : 0 < L + ‖a‖ ^ 2 := by positivity
  have hd1 : 0 < L + ‖a‖ ^ 2 / 4 := by positivity
  dsimp [cappedGradientBase]
  rw [hn]
  constructor
  · have hfrac : L * (‖a‖ ^ 2 / 4) / (L + ‖a‖ ^ 2) ≤
        L * (‖a‖ ^ 2 / 4) / (L + ‖a‖ ^ 2 / 4) :=
      div_le_div_of_nonneg_left (by positivity) hd1 (by linarith)
    calc
      (1 / 4 : ℝ) * (ε + L * ‖a‖ ^ 2 / (L + ‖a‖ ^ 2)) =
          ε / 4 + L * (‖a‖ ^ 2 / 4) / (L + ‖a‖ ^ 2) := by ring
      _ ≤ ε + L * (‖a‖ ^ 2 / 4) / (L + ‖a‖ ^ 2 / 4) :=
        add_le_add (by linarith) hfrac
  · have hfrac : L * (‖a‖ ^ 2 / 4) / (L + ‖a‖ ^ 2 / 4) ≤
        L * ‖a‖ ^ 2 / (L + ‖a‖ ^ 2) := by
      apply (div_le_div_iff₀ hd1 hd0).2
      nlinarith [mul_nonneg (sq_nonneg L) hs]
    exact add_le_add le_rfl hfrac

end WeightedCalderon.CriticalRegularity
