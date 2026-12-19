module
public import NativeHalfspaceVerticalValue
public import Mathlib.Analysis.Convex.Basic

/-! The true upper halfspace closure and convexity, plus actual local half-ball
closure inclusions. The boundary is approached by real positive normal shifts.
No closure geometry is supplied as a certificate.
Codex AI; Mathlib convex/closure APIs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem actual_closure_upper_halfspace {m : ℕ} :
    closure (HalfSpace.upper (m+1)) =
      {x : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ x (Fin.last m)} := by
  have hClosed : IsClosed {x : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ x (Fin.last m)} :=
    isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous
  apply Subset.antisymm
  · exact closure_minimal (fun x hx => (show 0 ≤ x (Fin.last m) from le_of_lt hx)) hClosed
  · intro x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hd : 0 < ε/2 := by linarith only [hε]
    let y := x+(ε/2) • EuclideanSpace.single (Fin.last m) (1 : ℝ)
    have hy : y ∈ HalfSpace.upper (m+1) := by
      change 0 < y (Fin.last m)
      have hx0 : 0 ≤ x (Fin.last m) := hx
      dsimp only [y]
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply,ite_true,smul_eq_mul,mul_one]
      linarith only [hx0,hd]
    have hDist : dist x y = ε/2 := by
      rw [dist_comm]
      dsimp only [y]
      simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos hd,PiLp.norm_single,norm_one,mul_one]
    exact ⟨y,hy,hDist.trans_lt (by linarith only [hε])⟩

theorem actual_convex_upper_halfspace {m : ℕ} :
    Convex ℝ (HalfSpace.upper (m+1)) := by
  change Convex ℝ ((EuclideanSpace.proj (Fin.last m) :
    EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ).toLinearMap ⁻¹' Ioi 0)
  exact (convex_Ioi (0 : ℝ)).linear_preimage _

theorem actual_upper_halfball_closure_subset {m : ℕ}
    (P : EuclideanSpace ℝ (Fin (m+1))) (r : ℝ) :
    closure (ball P r ∩ HalfSpace.upper (m+1)) ⊆
      closedBall P r ∩ {x | 0 ≤ x (Fin.last m)} := by
  intro x hx
  refine ⟨?_,?_⟩
  · exact closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall hx
  · have hh := closure_mono (show ball P r ∩ HalfSpace.upper (m+1) ⊆ HalfSpace.upper (m+1)
      from inter_subset_right) hx
    simpa only [actual_closure_upper_halfspace] using hh

theorem actual_open_ball_closed_upper_subset_halfball_closure {m : ℕ}
    (P : EuclideanSpace ℝ (Fin (m+1))) (r : ℝ) :
    ball P r ∩ {x | 0 ≤ x (Fin.last m)} ⊆
      closure (ball P r ∩ HalfSpace.upper (m+1)) := by
  rw [←actual_closure_upper_halfspace]
  exact isOpen_ball.inter_closure

end WeightedCalderon.CriticalRegularity
