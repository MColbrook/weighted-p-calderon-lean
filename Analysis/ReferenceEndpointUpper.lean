module

public import BoundaryReferenceStripBand

/-! Actual reference endpoint upper bounds from true datum and cotangent norms.
The condition Cg*D<=1/2 and delta<=1 give the ENTIRE source segment upper
band, including its two endpoints, by actual CLM norm calculus.
No endpoint/annulus certificate or cap-dependent constant is supplied.
Codex AI; attributed norm/add/smul ordered-field calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem reference_state_upper_bound_from_explicit_budgets {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (Cg D μ δ t : ℝ) (hCg : 0 < Cg) (hD : 0 ≤ D) (hμ : 0 ≤ μ)
    (hδ : δ ≤ 1) (hCD : Cg*D ≤ 1/2)
    (hM : ‖M‖ ≤ Cg) (hr : ‖r‖ ≤ δ*μ/(2*Cg))
    (ht : 0 ≤ t) (htD : t ≤ D*μ) :
    ‖M (r+t • EuclideanSpace.single j 1)‖ ≤ μ := by
  have he : ‖EuclideanSpace.single j (1 : ℝ)‖=1 := by
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one]
  have hsingle : t • EuclideanSpace.single j (1 : ℝ)=EuclideanSpace.single j t := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]
    split_ifs <;> ring
  have htNorm : ‖t • EuclideanSpace.single j (1 : ℝ)‖=t := by
    rw [hsingle]
    simp only [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg ht]
  have hnorm : ‖r+t • EuclideanSpace.single j 1‖ ≤ ‖r‖+t := by
    have hh := norm_add_le r (t • EuclideanSpace.single j (1 : ℝ))
    rw [htNorm] at hh
    exact hh
  calc
    _ ≤ ‖M‖*‖r+t • EuclideanSpace.single j 1‖ := M.le_opNorm _
    _ ≤ Cg*(‖r‖+t) := mul_le_mul hM hnorm (norm_nonneg _) hCg.le
    _ ≤ Cg*(δ*μ/(2*Cg)+D*μ) :=
      mul_le_mul_of_nonneg_left (add_le_add hr htD) hCg.le
    _ = (δ/2+Cg*D)*μ := by field_simp <;> ring
    _ ≤ μ := by
      have hδμ := mul_le_mul_of_nonneg_right hδ hμ
      have hCDμ := mul_le_mul_of_nonneg_right hCD hμ
      nlinarith only [hδμ,hCDμ]

theorem reference_strip_endpoint_upper_bounds {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (Cg D μ δ lo k : ℝ) (hCg : 0 < Cg) (hD : 0 ≤ D) (hμ : 0 ≤ μ)
    (hδ : δ ≤ 1) (hCD : Cg*D ≤ 1/2)
    (hM : ‖M‖ ≤ Cg) (hr : ‖r‖ ≤ δ*μ/(2*Cg))
    (hlo : 0 ≤ lo) (hlok : lo ≤ k) (hkD : k ≤ D*μ) :
    ‖M (r+lo • EuclideanSpace.single j 1)‖ ≤ μ ∧
      ‖M (r+k • EuclideanSpace.single j 1)‖ ≤ μ :=
  ⟨reference_state_upper_bound_from_explicit_budgets M r j Cg D μ δ lo
      hCg hD hμ hδ hCD hM hr hlo (hlok.trans hkD),
   reference_state_upper_bound_from_explicit_budgets M r j Cg D μ δ k
      hCg hD hμ hδ hCD hM hr (hlo.trans hlok) hkD⟩

end WeightedCalderon.CriticalRegularity
