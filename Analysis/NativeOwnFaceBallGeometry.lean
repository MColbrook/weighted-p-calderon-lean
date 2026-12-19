module

public import ProjectedDatumCoreGeometry

/-! Genuine own-face interior balls fit the actual vertical cylinders.
The flat projection and normal functional are constructed continuous linear
maps; the small radius constant comes from their real operator norms.
This concerns flat geometry only, never the nonlinear physical projection.
Codex AI; reuses the proved Euclidean face isometry. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
open SobolevSpace.Trace.HalfSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_own_face_interior_ball_constant {m : ℕ}
    [Fact (0 < m+1)] :
    ∃ (P : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)))
      (ν : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ) (κ0 : ℝ),
      (∀ x, P x = joinTangentialNormal ((splitTangentialNormal x).1,0)) ∧
      (∀ x, ν x = x (Fin.last m)) ∧ 0 < κ0 ∧ κ0 ≤ 1/4 ∧
      ∀ (y : EuclideanSpace ℝ (Fin (m+1))) (t κ B : ℝ),
      y (Fin.last m) = t → 0 < t → 0 < κ → κ ≤ κ0 → 1 ≤ B →
      ∀ x ∈ ball y (κ*t),
        x ∈ HalfSpace.upper (m+1) ∧
        dist (splitTangentialNormal x).1 (splitTangentialNormal y).1 ≤ t/4 ∧
        3*t/4 ≤ x (Fin.last m) ∧ x (Fin.last m) ≤ 5*t/4 ∧
        x ∈ ball (P y) (8*B*t) := by
  classical
  obtain ⟨P,hP⟩ := exists_actual_zero_normal_projection_clm (m := m)
  let ν : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)
  let D : ℝ := ‖P‖+‖ν‖+1
  let κ0 : ℝ := 1/(4*D)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hOne : 1 ≤ D := by dsimp only [D]; linarith [norm_nonneg P,norm_nonneg ν]
  have hProd (A : ℝ) (hAD : A ≤ D) : A*κ0 ≤ 1/4 := by
    calc
      A*κ0 = A/(4*D) := by dsimp only [κ0]; ring
      _ ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < 4*D)).mpr (by nlinarith)
  have hκ0 : 0 < κ0 := by dsimp only [κ0]; positivity
  have hκ01 : κ0 ≤ 1/4 := by simpa only [one_mul] using hProd 1 hOne
  have hPκ : ‖P‖*κ0 ≤ 1/4 := hProd ‖P‖ (by dsimp only [D]; linarith [norm_nonneg ν])
  have hνκ : ‖ν‖*κ0 ≤ 1/4 := hProd ‖ν‖ (by dsimp only [D]; linarith [norm_nonneg P])
  refine ⟨P,ν,κ0,hP,(fun _ => rfl),hκ0,hκ01,?_⟩
  intro y t κ B hy ht hκ hκκ0 hB x hx
  have hdist : dist x y ≤ κ*t := (mem_ball.mp hx).le
  have hπdist : dist (splitTangentialNormal x).1 (splitTangentialNormal y).1 =
      ‖P (x-y)‖ := by
    rw [←dist_join_tangential_zero (splitTangentialNormal x).1 (splitTangentialNormal y).1]
    rw [←hP x,←hP y,dist_eq_norm,←map_sub]
  have hTang : dist (splitTangentialNormal x).1 (splitTangentialNormal y).1 ≤ t/4 := by
    rw [hπdist]
    calc
      ‖P (x-y)‖ ≤ ‖P‖*‖x-y‖ := P.le_opNorm _
      _ ≤ ‖P‖*(κ*t) := by rw [←dist_eq_norm]; exact mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ ≤ (1/4)*t := by
        have hh := (mul_le_mul_of_nonneg_left hκκ0 (norm_nonneg P)).trans hPκ
        nlinarith only [mul_le_mul_of_nonneg_right hh ht.le]
      _ = t/4 := by ring
  have hNorm : |x (Fin.last m)-t| ≤ t/4 := by
    have he : |x (Fin.last m)-t| = ‖ν (x-y)‖ := by simp [ν,hy,Real.norm_eq_abs]
    rw [he]
    calc
      ‖ν (x-y)‖ ≤ ‖ν‖*‖x-y‖ := ν.le_opNorm _
      _ ≤ ‖ν‖*(κ*t) := by rw [←dist_eq_norm]; exact mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ ≤ (1/4)*t := by
        have hh := (mul_le_mul_of_nonneg_left hκκ0 (norm_nonneg ν)).trans hνκ
        nlinarith only [mul_le_mul_of_nonneg_right hh ht.le]
      _ = t/4 := by ring
  have hLow : 3*t/4 ≤ x (Fin.last m) := by linarith [(abs_le.mp hNorm).1]
  have hHigh : x (Fin.last m) ≤ 5*t/4 := by linarith [(abs_le.mp hNorm).2]
  have hyDist : dist y (P y) = t := by
    have he : y-P y = EuclideanSpace.single (Fin.last m) t := by
      rw [hP y]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hy]
    rw [dist_eq_norm,he]
    simp [abs_of_pos ht]
  refine ⟨(by change 0 < x (Fin.last m); linarith),hTang,hLow,hHigh,?_⟩
  have hκquarter := hκκ0.trans hκ01
  have htri := dist_triangle x y (P y)
  rw [hyDist] at htri
  have hκt := mul_le_mul_of_nonneg_right hκquarter ht.le
  have hBt := mul_le_mul_of_nonneg_right hB ht.le
  exact lt_of_le_of_lt htri (by nlinarith)

end WeightedCalderon.CriticalRegularity
