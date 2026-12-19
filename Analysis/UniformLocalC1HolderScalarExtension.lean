module
public import SupportedC1HolderProduct
public import SmoothCompactHolderBounds
public import SecondOrderBallCutoffs
public import HolderScalarAnchorBounds

/-! Uniform-before-state local actual scalar extension with real anchor budgets. Codex AI adapts with attribution the existing genuine local scalar proof. A genuine local C1 scalar and actual Holder Frechet derivative on an open
ball construct ONE global compact C1 scalar with actual global same-exponent
derivative Holder, agreeing on a smaller CLOSED ball. True anchor-based
derivative/value bounds come from Holder and the actual convex mean value
theorem. No ambient extension or scalar jet certificate is supplied.
Codex AI; attributed Mathlib MVT and existing actual supported scalar product. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_actual_local_C1_holder_scalar_extension
    {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0<r)
    (M0 N0 C a : ℝ≥0) (ha1 : a≤1) :
    ∃ (A M N : ℝ≥0),
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 u (ball P r) →
      HolderOnWith C a (fderiv ℝ u) (ball P r) →
      ‖u P‖≤M0 → ‖fderiv ℝ u P‖≤N0 →
      ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ HolderWith A a (fderiv ℝ F) ∧
        (∀ x,‖fderiv ℝ F x‖≤N) ∧
        (∀ x∈closedBall P (r/4),‖F x‖≤M) ∧
        EqOn F u (closedBall P (r/4)) := by
  classical
  have hP : P ∈ ball P r := mem_ball_self hr
  let N : ℝ≥0 := ⟨(N0 : ℝ)+(C : ℝ)*r^(a : ℝ),by positivity⟩
  let M : ℝ≥0 := ⟨(M0 : ℝ)+(N : ℝ)*r,by positivity⟩
  obtain ⟨D1,D2,hD1,hD2,hCut⟩ :=
    exists_ball_cutoffs_with_first_second_coordinate_bounds (n := n)
  obtain ⟨χ,hχSupp,hχOne,hχRange,hχD,hχDD⟩ :=
    hCut P (r/3) (r/2) (by positivity) (by linarith only [hr])
  have hχU : tsupport χ.toFun ⊆ ball P r :=
    hχSupp.trans (ball_subset_ball (by linarith only [hr]))
  obtain ⟨Cχ,Cχd,Mχ,Mχd,hχH,hχdH,hχM,hχdM⟩ :=
    exists_smooth_compact_scalar_cutoff_bounds χ.toFun χ.contDiff χ.hasCompactSupport a ha1
  obtain ⟨A,hProduct⟩ := exists_uniform_supported_C1_holder_product
    (ball P r) isOpen_ball (convex_ball P r) χ.toFun
    (χ.contDiff.of_le (by simp)) χ.hasCompactSupport hχU
    Cχ Cχd Mχ Mχd M N C a ha1 hχH hχdH hχM hχdM
  refine ⟨A,M,Mχ*N+M*Mχd,?_⟩
  intro u hu hHolder huP hDuP
  have hDBound : ∀ x ∈ ball P r,‖fderiv ℝ u x‖ ≤ N := by
    intro x hx
    have hH : ‖fderiv ℝ u x-fderiv ℝ u P‖ ≤ (C : ℝ)*dist x P^(a : ℝ) := by
      simpa only [dist_eq_norm] using hHolder.dist_le hx hP
    have hPow : dist x P^(a : ℝ) ≤ r^(a : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le a.coe_nonneg
    calc
      ‖fderiv ℝ u x‖ ≤ ‖fderiv ℝ u x-fderiv ℝ u P‖+‖fderiv ℝ u P‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (fderiv ℝ u x-fderiv ℝ u P) (fderiv ℝ u P)
      _ ≤ (C : ℝ)*dist x P^(a : ℝ)+‖fderiv ℝ u P‖ := add_le_add hH le_rfl
      _ ≤ (C : ℝ)*r^(a : ℝ)+‖fderiv ℝ u P‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hPow C.coe_nonneg) le_rfl
      _ ≤ (C : ℝ)*r^(a : ℝ)+(N0 : ℝ) := add_le_add le_rfl hDuP
      _ = (N : ℝ) := by
        change (C : ℝ)*r^(a : ℝ)+(N0 : ℝ)=(N0 : ℝ)+(C : ℝ)*r^(a : ℝ)
        ring
  have hD : ∀ x ∈ ball P r,DifferentiableAt ℝ u x :=
    fun x hx => ((hu x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hVBound : ∀ x ∈ ball P r,‖u x‖ ≤ M := by
    intro x hx
    have hv : ‖u x-u P‖ ≤ (N : ℝ)*‖x-P‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u)
        (s := ball P r) hD hDBound (convex_ball P r) hP hx
    calc
      ‖u x‖ ≤ ‖u x-u P‖+‖u P‖ := by
        simpa only [sub_add_cancel] using norm_add_le (u x-u P) (u P)
      _ ≤ (N : ℝ)*‖x-P‖+‖u P‖ := add_le_add hv le_rfl
      _ ≤ (N : ℝ)*r+‖u P‖ := by
        rw [←dist_eq_norm]
        exact add_le_add (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le N.coe_nonneg) le_rfl
      _ ≤ (N : ℝ)*r+(M0 : ℝ) := add_le_add le_rfl huP
      _ = (M : ℝ) := by
        change (N : ℝ)*r+(M0 : ℝ)=(M0 : ℝ)+(N : ℝ)*r
        ring
  obtain ⟨hF,hFc,hFD,hFH⟩ := hProduct u hu hVBound hDBound hHolder
  let F := fun x => χ.toFun x*u x
  have hEq : EqOn F u (closedBall P (r/4)) := by
    intro x hx
    change χ.toFun x*u x = u x
    rw [hχOne x (closedBall_subset_closedBall (by linarith only [hr]) hx),one_mul]
  refine ⟨F,hF,hFc,hFH,hFD,?_,hEq⟩
  intro x hx
  rw [hEq hx]
  apply hVBound
  have hd : dist x P ≤ r/4 := hx
  change dist x P < r
  linarith only [hd,hr]

end WeightedCalderon.CriticalRegularity
