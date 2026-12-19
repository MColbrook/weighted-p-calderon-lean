module

public import HalfspaceNormalLargeLowerAlternative
public import HalfspaceBoundaryMeasureBudget

/-! A genuine halfspace ball has a fixed dimensional positive volume budget.
The proof puts an actual Euclidean ball strictly above the boundary, then uses
Mathlib's Haar scaling and measure monotonicity. Codex AI.
No integration oracle or prescribed half-ball measure is used. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_boundary_ball_volume_lower_bound {m : ℕ}
    [Fact (0 < m+1)] :
    ∃ β : ℝ, 0 < β ∧
      ∀ P : EuclideanSpace ℝ (Fin (m+1)), P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ, 0 < R →
      2*β*R^(m+1) ≤
        (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (ball P R) := by
  classical
  let v : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (m+1))) 1)
  have hv : 0 < v := by
    dsimp only [v, Measure.real]
    exact ENNReal.toReal_pos
      (ne_of_gt (isOpen_ball.measure_pos _ (by simp))) (by finiteness)
  let β : ℝ := v/(2*4^(m+1))
  refine ⟨β, by dsimp only [β]; positivity, ?_⟩
  intro P hP R hR
  let e : EuclideanSpace ℝ (Fin (m+1)) :=
    EuclideanSpace.single (PDE.Common.lastIndex (n := m+1)) 1
  let Q := P+(R/2) • e
  have he : ‖e‖ = 1 := by simp [e]
  have hPQ : dist Q P = R/2 := by
    rw [dist_eq_norm]
    simp only [Q, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R/2)]
  have hsub : ball Q (R/4) ⊆ ball P R ∩ HalfSpace.upper (m+1) := by
    intro x hx
    have hdist : dist x Q < R/4 := hx
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (dist_triangle x Q P) (by rw [hPQ]; linarith)
    · change 0 < x (PDE.Common.lastIndex (n := m+1))
      have hp : P (PDE.Common.lastIndex (n := m+1)) = 0 := hP
      have hq : Q (PDE.Common.lastIndex (n := m+1)) = R/2 := by simp [Q,e,hp]
      have hcoord := PiLp.norm_apply_le (x-Q) (PDE.Common.lastIndex (n := m+1))
      have habs : |x (PDE.Common.lastIndex (n := m+1))-R/2| < R/4 := by
        apply lt_of_le_of_lt _ hdist
        simpa only [dist_eq_norm, PiLp.sub_apply, hq, Real.norm_eq_abs] using hcoord
      exact lt_of_lt_of_le (by linarith : 0 < R/2-R/4)
        (by linarith [neg_abs_le (x (PDE.Common.lastIndex (n := m+1))-R/2)])
  have hvol : volume.real (ball Q (R/4)) ≤
      (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (ball P R) := by
    change volume.real (ball Q (R/4)) ≤
      (volume.restrict (HalfSpace.upper (m+1))).real (ball P R)
    change (volume (ball Q (R/4))).toReal ≤
      ((volume.restrict (HalfSpace.upper (m+1))) (ball P R)).toReal
    rw [Measure.restrict_apply isOpen_ball.measurableSet]
    exact measureReal_mono hsub
      ((measure_mono inter_subset_left).trans_lt (measure_ball_lt_top (x := P) (r := R))).ne
  rw [euclidean_boundary_ball_real_volume Q (R/4) (by positivity)] at hvol
  calc
    2*β*R^(m+1) = (R/4)^(m+1)*v := by dsimp only [β]; rw [div_pow]; field_simp <;> ring
    _ ≤ _ := hvol

end WeightedCalderon.CriticalRegularity
