module
public import NativeContinuousPointwiseTraceValue

/-! The actual height trace error forces the genuine scalar boundary limit.
The datum is evaluated at the real flat projection and its continuity is used.
This is the scalar continuity needed for the attributed Mathlib boundary
derivative extension theorem; no boundary value certificate is supplied.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem actual_upper_trace_limit_of_height_value_error
    {m : ℕ} (vc f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : Continuous f)
    (Pflat : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)))
    (P : EuclideanSpace ℝ (Fin (m+1))) (hPflat : Pflat P = P)
    (hPnormal : P (Fin.last m) = 0)
    (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (hBound : ∀ x ∈ ball P r ∩ HalfSpace.upper (m+1),
      |vc x-f (Pflat x)| ≤ M*x (Fin.last m)) :
    Tendsto vc (nhdsWithin P (HalfSpace.upper (m+1))) (nhds (f P)) := by
  have hDatum : Tendsto (fun x => f (Pflat x))
      (nhdsWithin P (HalfSpace.upper (m+1))) (nhds (f P)) := by
    have hc : ContinuousWithinAt (fun x => f (Pflat x)) (HalfSpace.upper (m+1)) P :=
      (hf.comp Pflat.continuous).continuousAt.continuousWithinAt
    change Tendsto (fun x => f (Pflat x)) (nhdsWithin P (HalfSpace.upper (m+1)))
      (nhds (f (Pflat P))) at hc
    simpa only [hPflat] using hc
  apply Metric.tendsto_nhdsWithin_nhds.2
  intro ε hε
  obtain ⟨δf,hδf,hDatumControl⟩ := Metric.tendsto_nhdsWithin_nhds.1 hDatum
    (ε/2) (by linarith only [hε])
  let δ : ℝ := min r (min δf (ε/(2*(M+1))))
  have hMp : 0 < M+1 := by linarith only [hM]
  have hδ : 0 < δ := lt_min hr (lt_min hδf (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro y hy hyd
  have hyBall : y ∈ ball P r := mem_ball.mpr (hyd.trans_le (min_le_left _ _))
  have hydf : dist y P < δf :=
    hyd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hydε : dist y P < ε/(2*(M+1)) :=
    hyd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hHeight : y (Fin.last m) ≤ dist y P := by
    have hh := PiLp.norm_apply_le (y-P) (Fin.last m)
    have he : |y (Fin.last m)| ≤ dist y P := by
      simpa only [Real.norm_eq_abs,PiLp.sub_apply,hPnormal,sub_zero,dist_eq_norm] using hh
    exact (le_abs_self _).trans he
  have hError : dist (vc y) (f (Pflat y)) < ε/2 := by
    calc
      _ = |vc y-f (Pflat y)| := by rw [dist_eq_norm,Real.norm_eq_abs]
      _ ≤ M*y (Fin.last m) := hBound y ⟨hyBall,hy⟩
      _ ≤ M*dist y P := mul_le_mul_of_nonneg_left hHeight hM
      _ ≤ (M+1)*dist y P := mul_le_mul_of_nonneg_right (by linarith only [hM]) dist_nonneg
      _ < (M+1)*(ε/(2*(M+1))) := mul_lt_mul_of_pos_left hydε hMp
      _ = ε/2 := by field_simp [hMp.ne'] <;> ring
  have hDatumError : dist (f (Pflat y)) (f P) < ε/2 := hDatumControl hy hydf
  exact (dist_triangle (vc y) (f (Pflat y)) (f P)).trans_lt
    (by linarith only [hError,hDatumError])

end WeightedCalderon.CriticalRegularity
