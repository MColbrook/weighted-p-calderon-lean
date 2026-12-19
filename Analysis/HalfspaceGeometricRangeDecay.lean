module

public import HalfspaceIntervalContraction

/-! Geometric decay for genuine all-H1 halfspace equations with bounded vector
forcing. The coefficient and forcing scale are fixed before every radius and
every iteration index. Oscillation intervals are actually constructed from
the prior contraction; no boundary Holder certificate is assumed.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_all_H1_geometric_range_decay {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (α Λ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ δ θ : ℝ, 0 < δ ∧ 1/2 < θ ∧ θ < 1 ∧
      ∀ P : EuclideanSpace ℝ (Fin (m+1)), P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ, 0 < R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ M lo hi : ℝ),
      0 < σ → 0 ≤ M → lo ≤ hi →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        lo ≤ wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x ≤ hi) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i, ξ i*ξ i) ≤ ∑ i, ∑ j, A i j x*ξ j*ξ i) →
      (∀ i j, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        ‖A i j x‖ ≤ Λ*σ) →
      (∀ j, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        ‖F j x‖ ≤ M*σ) →
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V) =
            -(∑ j, ⟪F j, wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) →
      ∀ j : ℕ, ∃ lo' hi' : ℝ,
        lo ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ hi ∧
        hi'-lo' ≤ ((hi-lo)+(M*R)/(δ*θ))*θ^j ∧
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (R/4^j) →
          lo' ≤ wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x ≤ hi') := by
  classical
  obtain ⟨δ,k,hδ,hk,hk1,hStep⟩ :=
    exists_halfspace_all_H1_interval_contraction hq2 hq α Λ hα hΛ
  let θ : ℝ := (1+k)/2
  have hθ : 1/2 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have hkθ : k ≤ θ := by dsimp only [θ]; linarith
  have hθ0 : 0 ≤ θ := by linarith
  refine ⟨δ,θ,hδ,hθ,hθ1,?_⟩
  intro P hP R hR A F U σ M lo hi hσ hM hLoHi hRange hEll hA hF hEq
  let D : ℝ := (hi-lo)+(M*R)/(δ*θ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDwidth : hi-lo ≤ D := by
    dsimp only [D]
    have hh : 0 ≤ (M*R)/(δ*θ) := by positivity
    linarith
  have hDforce : (M*R)/δ ≤ D*θ := by
    have htpos : 0 < θ := by linarith
    have he : ((M*R)/(δ*θ))*θ = (M*R)/δ := by field_simp
    dsimp only [D]
    rw [add_mul,he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hLoHi) hθ0]
  intro j
  induction j with
  | zero =>
    refine ⟨lo,hi,le_rfl,hLoHi,le_rfl,?_,?_⟩
    · simpa only [pow_zero,mul_one] using hDwidth
    · simpa only [pow_zero,div_one] using hRange
  | succ j ih =>
    obtain ⟨lj,hj,hL,hLH,hH,hW,hBounds⟩ := ih
    let r : ℝ := R/4^j
    have hr : 0 < r := by dsimp only [r]; positivity
    have hrR : r ≤ R := by
      dsimp only [r]
      exact div_le_self hR.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
    have hEllj : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P r →
        ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i, ξ i*ξ i) ≤ ∑ i, ∑ j, A i j x*ξ j*ξ i := by
      filter_upwards [hEll] with x hx he
      exact hx (ball_subset_ball hrR he)
    have hAj (i j') : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P r →
        ‖A i j' x‖ ≤ Λ*σ := by
      filter_upwards [hA i j'] with x hx he
      exact hx (ball_subset_ball hrR he)
    have hFj (i) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P r →
        ‖F i x‖ ≤ M*σ := by
      filter_upwards [hF i] with x hx he
      exact hx (ball_subset_ball hrR he)
    obtain ⟨l',h',hll,horder,hhh,hwidth,hbounds⟩ :=
      hStep P hP r hr A F U σ M lj hj hσ hM hLH hBounds hEllj hAj hFj hEq
    refine ⟨l',h',hL.trans hll,horder,hhh.trans hH,?_,?_⟩
    · apply hwidth.trans
      apply max_le
      · calc
          k*(hj-lj) ≤ k*(D*θ^j) := mul_le_mul_of_nonneg_left hW (by linarith)
          _ ≤ θ*(D*θ^j) := mul_le_mul_of_nonneg_right hkθ (mul_nonneg hD (pow_nonneg hθ0 _))
          _ = D*θ^(j+1) := by rw [pow_succ]; ring
      · have hpow : (1/4 : ℝ)^j ≤ θ^j := by gcongr; linarith
        have hMr : (M*r)/δ = ((M*R)/δ)*(1/4 : ℝ)^j := by
          dsimp only [r]
          rw [div_pow]
          ring
        rw [hMr]
        calc
          ((M*R)/δ)*(1/4 : ℝ)^j ≤ (D*θ)*θ^j :=
            mul_le_mul hDforce hpow (by positivity) (mul_nonneg hD hθ0)
          _ = D*θ^(j+1) := by rw [pow_succ]; ring
    · have he : r/4 = R/4^(j+1) := by dsimp only [r]; rw [pow_succ]; ring
      simpa only [he] using hbounds

end WeightedCalderon.CriticalRegularity
