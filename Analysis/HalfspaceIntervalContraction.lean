module

public import HalfspaceUnitRangeContraction

/-! Quantitative oscillation contraction on every real boundary ball.
Every affine normalization uses a compact native H1 state and its actual load.
The result retains the forcing alternative, rather than assuming initial
smallness of the forcing relative to an unknown oscillation. Codex AI
Codex AI, reusing the proved all-H1 median contraction. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_all_H1_interval_contraction {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (α Λ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ δ k : ℝ, 0 < δ ∧ 1/2 < k ∧ k < 1 ∧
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
      ∃ lo' hi' : ℝ, lo ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ hi ∧
        hi'-lo' ≤ max (k*(hi-lo)) ((M*R)/δ) ∧
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (R/4) →
          lo' ≤ wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x ≤ hi') := by
  classical
  obtain ⟨δ,k,hδ,hk,hk1,hUnit⟩ :=
    exists_halfspace_all_H1_unit_range_contraction hq2 hq α Λ hα hΛ
  obtain ⟨D,hD,hCutoff⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound
  refine ⟨δ,k,hδ,hk,hk1,?_⟩
  intro P hP R hR A F U σ M lo hi hσ hM hLoHi hRange hEll hA hF hEq
  by_cases hforce : hi-lo ≤ (M*R)/δ
  · refine ⟨lo,hi,le_rfl,hLoHi,le_rfl,hforce.trans (le_max_right _ _),?_⟩
    filter_upwards [hRange] with x hh hx
    exact hh (ball_subset_ball (by linarith : R/4 ≤ R) hx)
  · have hw : 0 < hi-lo := by
      have hz : 0 ≤ (M*R)/δ := by positivity
      exact hz.trans_lt (lt_of_not_ge hforce)
    let t : ℝ := 1/(hi-lo)
    have ht : 0 < t := by dsimp only [t]; positivity
    have htprod : t*(hi-lo) = 1 := by dsimp only [t]; field_simp
    obtain ⟨η,hη,hone,hη01,hηD⟩ := hCutoff P R (2*R) hR (by linarith)
    let H := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
    let V := t • (U-lo • H)
    let Fv := nativeAffineEquationLoad A F H lo t
    obtain ⟨hb,hl⟩ := halfspace_test_affine_normalization_core (ball P R) isOpen_ball η
      (fun x hx => hone x (ball_subset_closedBall hx)) A F U lo t
    change (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
      wkpBaseCoordinateCLM V x = t*(wkpBaseCoordinateCLM U x-lo)) at hb
    have hrad : 2*(R/2) = R := by ring
    have htarget : (R/2)/2 = R/4 := by ring
    have hvRange : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (2*(R/2)) →
        0 ≤ wkpBaseCoordinateCLM V x ∧ wkpBaseCoordinateCLM V x ≤ 1 := by
      rw [hrad]
      filter_upwards [hb,hRange] with x hbx hu hx
      rw [hbx hx]
      refine ⟨mul_nonneg ht.le (sub_nonneg.mpr (hu hx).1),?_⟩
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hu hx).2 lo) ht.le).trans_eq htprod
    have hvF (j) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (2*(R/2)) → ‖Fv j x‖ ≤ (t*M)*σ := by
      rw [hrad]
      filter_upwards [hl j,hF j] with x hj hf hx
      rw [show Fv j x = t*F j x from hj hx, norm_mul, Real.norm_eq_abs, abs_of_pos ht]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hf hx) ht.le
    have hvsmall : (t*M)*(R/2) ≤ δ := by
      have hh : M*R < (hi-lo)*δ := (div_lt_iff₀ hδ).mp (lt_of_not_ge hforce)
      have hhalf : M*(R/2) ≤ (hi-lo)*δ := by nlinarith
      have heq : (t*M)*(R/2) = (M*(R/2))/(hi-lo) := by dsimp only [t]; ring
      rw [heq]
      exact (div_le_iff₀ hw).mpr (by nlinarith)
    have hvEll := hEll
    rw [←hrad] at hvEll
    have hvA := hA
    rw [←hrad] at hvA
    have hdrop := hUnit P hP (R/2) (by positivity) A Fv V σ (t*M) hσ
      (mul_nonneg ht.le hM) hvRange hvEll hvA hvF
      (native_all_H1_vector_equation_affine A F U H hEq lo t) hvsmall
    have hk0 : 0 ≤ k := by linarith
    have hwidth : 0 ≤ hi-lo := hw.le
    rcases hdrop with hu | hlower
    · refine ⟨lo,lo+k*(hi-lo),le_rfl,by nlinarith,by nlinarith,
        (by have hh := le_max_left (k*(hi-lo)) ((M*R)/δ); linarith),?_⟩
      rw [htarget] at hu
      filter_upwards [hb,hRange,hu] with x hbx hr hx he
      have heR := ball_subset_ball (by linarith : R/4 ≤ R) he
      refine ⟨(hr heR).1,?_⟩
      have hh := mul_le_mul_of_nonneg_left (hx he) hw.le
      rw [hbx heR] at hh
      have heq : (hi-lo)*(t*(wkpBaseCoordinateCLM U x-lo)) =
          wkpBaseCoordinateCLM U x-lo := by
        calc _ = (t*(hi-lo))*(wkpBaseCoordinateCLM U x-lo) := by ring
             _ = _ := by rw [htprod,one_mul]
      rw [heq] at hh
      linarith
    · refine ⟨hi-k*(hi-lo),hi,by nlinarith,by nlinarith,le_rfl,
        (by have hh := le_max_left (k*(hi-lo)) ((M*R)/δ); linarith),?_⟩
      rw [htarget] at hlower
      filter_upwards [hb,hRange,hlower] with x hbx hr hx he
      have heR := ball_subset_ball (by linarith : R/4 ≤ R) he
      refine ⟨?_,(hr heR).2⟩
      have hh := mul_le_mul_of_nonneg_left (hx he) hw.le
      rw [hbx heR] at hh
      have heq : (hi-lo)*(t*(wkpBaseCoordinateCLM U x-lo)) =
          wkpBaseCoordinateCLM U x-lo := by
        calc _ = (t*(hi-lo))*(wkpBaseCoordinateCLM U x-lo) := by ring
             _ = _ := by rw [htprod,one_mul]
      rw [heq] at hh
      nlinarith

end WeightedCalderon.CriticalRegularity
