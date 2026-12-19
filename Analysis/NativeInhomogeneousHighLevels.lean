module

public import NativeUpperStripMeasure
public import NativeFiniteStripCounting

/-!
# Actual inhomogeneous high-level decay

A real positive load threshold and a terminal level are chosen before
all genuine coefficients and weak states. Only finitely many strip
estimates are used, so the load divided by the decreasing remaining
height is uniformly controlled through that terminal level. This proves
the measure alternative from the actual inhomogeneous equation, without
replacing it by a homogeneous one or assuming a strip estimate.
Author: Codex AI. The finite-level construction
follows PDEAtlas Team's Apache2.0 DeGiorgi.HighLevels argument, with its
inhomogeneous height dependence proved explicitly here.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem exists_actual_inhomogeneous_high_level_with_small_measure
    {n : ℕ} [Fact (0 < n)] {α Λ m ε k0 : ℝ}
    (hα : 0 < α) (hΛ : 0 ≤ Λ) (hm : 0 < m) (hε : 0 < ε)
    (hk0 : 0 ≤ k0) (hk01 : k0 < 1) :
    ∃ δ k : ℝ, 0 < δ ∧ k0 ≤ k ∧ k < 1 ∧ δ ≤ 1-k ∧
      ∀ A D : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
      (∀ i j,‖D i j‖ ≤ Λ) → AEUniformlyElliptic D α →
      ∀ (f : DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2))
        (u : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2)),
      IsInteriorWeakDivergenceSolution A f u →
      (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),‖f x‖ ≤ δ) →
      (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),wkpBaseCoordinateCLM u x ≤ 1) →
      m ≤ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real
        {x | wkpBaseCoordinateCLM u x ≤ k0} →
      (∀ i j,∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        k0 < wkpBaseCoordinateCLM u x → A i j x=D i j x) →
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real
        {x | k < wkpBaseCoordinateCLM u x} ≤ ε := by
  let Euc := EuclideanSpace ℝ (Fin n)
  obtain ⟨P,hP,hstrip⟩ := exists_actual_upper_level_strip_measure_bound (n := n) hα hΛ hm
  let μ := volume.restrict (ball (0 : Euc) 1)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let C := P*μ.real univ+1
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε^2)
  have hNpos : (0 : ℝ) < N := (div_pos hC (sq_pos_of_pos hε)).trans hN
  let L (j : ℕ) := 1-(1-k0)*(1/2 : ℝ)^j
  have hL : StrictMono L := fun i j hij =>
    sub_lt_sub_left (mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij) (sub_pos.mpr hk01)) 1
  have hL0 : L 0=k0 := by simp [L]
  have hLlower (j : ℕ) : k0 ≤ L j := by simpa only [hL0] using hL.monotone (Nat.zero_le j)
  have hL1 (j : ℕ) : L j < 1 := sub_lt_self 1 (mul_pos (sub_pos.mpr hk01) (pow_pos (by norm_num) j))
  have hnext (j : ℕ) : (1+L j)/2=L (j+1) := by dsimp only [L]; rw [pow_succ]; ring
  refine ⟨1-L N,L N,sub_pos.mpr (hL1 N),hLlower N,hL1 N,le_rfl,?_⟩
  intro A D hDnorm hDell f u hu hf hupper hlower hmatch
  have hstep (j : ℕ) (hj : j<N) : μ.real {x | L (j+1) ≤ wkpBaseCoordinateCLM u x}^2 ≤
      P*μ.real {x | L j < wkpBaseCoordinateCLM u x ∧ wkpBaseCoordinateCLM u x < L (j+1)} := by
    have hload : 1-L N ≤ 1-L j := sub_le_sub_left (hL.monotone hj.le) 1
    have hmj (i j' : Fin n) : ∀ᵐ x ∂domainMeasure n (ball (0 : Euc) 2),
        L j < wkpBaseCoordinateCLM u x → A i j' x=D i j' x := by
      filter_upwards [hmatch i j'] with x hx hlevel
      exact hx ((hLlower j).trans_lt hlevel)
    simpa only [hnext] using hstrip A D hDnorm hDell f u hu (1-L N)
      (sub_nonneg.mpr (hL1 N).le) hf hupper k0 hk0 hlower (L j) (hLlower j) (hL1 j) hload hmj
  have hd := (finite_level_measure_sq_le_of_strip_control μ (wkpBaseCoordinateCLM u)
    (Lp.stronglyMeasurable _).measurable L hL hP.le N hstep).trans
      (le_add_of_nonneg_right zero_le_one)
  have hbound : μ.real {x | L N ≤ wkpBaseCoordinateCLM u x} ≤ ε := by
    by_contra h
    have hlt := lt_of_not_ge h
    have hsq : ε^2 < μ.real {x | L N ≤ wkpBaseCoordinateCLM u x}^2 :=
      (sq_lt_sq₀ hε.le measureReal_nonneg).mpr hlt
    have hc : C < (N : ℝ)*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
    linarith [mul_lt_mul_of_pos_left hsq hNpos]
  have hsets : {x | L N < wkpBaseCoordinateCLM u x} ⊆ {x | L N ≤ wkpBaseCoordinateCLM u x} := by
    intro x hx
    change L N < wkpBaseCoordinateCLM u x at hx
    change L N ≤ wkpBaseCoordinateCLM u x
    exact le_of_lt hx
  exact (measureReal_mono (μ := μ) hsets).trans hbound


end WeightedCalderon.CriticalRegularity
