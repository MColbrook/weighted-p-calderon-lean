module

public import SmoothFlux

/-!
# Globally smooth norm powers agreeing on the noncritical region

A true smooth cutoff removes the origin. On every vector of norm at least
the prescribed positive radius, the constructed scalar function equals the
literal real power ‖Q‖^r. This applies to every real r, in particular -2
and p-2 in the nonlinear relative-square decomposition.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Approximation

open Set Filter
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cutoffNormPower (r : ℝ) (χ : E → ℝ) (Q : E) : ℝ :=
  (1 - χ Q) * ‖Q‖ ^ r

theorem cutoffNormPower_contDiff (r : ℝ) (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (V : Set E) (hV : IsOpen V) (h0V : (0 : E) ∈ V) (hχone : EqOn χ (fun _ => 1) V) :
    ContDiff ℝ ∞ (cutoffNormPower r χ) := by
  rw [contDiff_iff_contDiffAt]
  intro Q
  by_cases hQ : Q = 0
  · subst Q
    have hzero : cutoffNormPower r χ =ᶠ[nhds (0 : E)] fun _ => (0 : ℝ) := by
      filter_upwards [hV.mem_nhds h0V] with y hy
      simp only [cutoffNormPower, hχone hy, sub_self, zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) 0)
      |>.congr_of_eventuallyEq hzero
  · exact (contDiffAt_const.sub hχ.contDiffAt).mul
      ((contDiffAt_norm ℝ hQ).rpow_const_of_ne (norm_ne_zero_iff.mpr hQ))

theorem exists_smooth_normPower_regularization [FiniteDimensional ℝ E]
    (r c : ℝ) (hc : 0 < c) :
    ∃ S : E → ℝ, ContDiff ℝ ∞ S ∧ ∀ Q : E, c ≤ ‖Q‖ → S Q = ‖Q‖ ^ r := by
  obtain ⟨χ, V, hχ, _, hχball, hV, h0V, _, hχone, _⟩ :=
    Extension.exists_cutoff_one_near_compact ({0} : Set E) (Metric.ball 0 c)
      isCompact_singleton Metric.isOpen_ball (by simpa using hc)
  let S := cutoffNormPower r χ
  refine ⟨S, cutoffNormPower_contDiff r χ hχ V hV (h0V (mem_singleton 0)) hχone, ?_⟩
  intro Q hQ
  have hout : Q ∉ tsupport χ := by
    intro hin
    have hlt : ‖Q‖ < c := by
      simpa only [Metric.mem_ball, dist_zero_right] using hχball hin
    exact (not_lt_of_ge hQ) hlt
  simp only [S, cutoffNormPower, image_eq_zero_of_notMem_tsupport hout, sub_zero, one_mul]

end WeightedCalderon.Approximation
