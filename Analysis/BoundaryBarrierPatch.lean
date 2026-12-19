module

public import BoundaryQuadraticAugmentation

/-!
# Actual boundary-barrier value budgets and constant patch locality

The exponential profile has its real one-sided linear bound.  A genuine
lateral quadratic term dominates a uniform scalar solution bound away
from the central ball, and the actual patched smooth function can be
constant outside the local chart.  True Frechet locality identifies the
literal weighted capped differential operator wherever the patch agrees
on an open set.  No weak comparison or PDE premise is asserted here.
Author: Codex AI.  Reuse: Mathlib exponential convexity,
ordered-field/ring proofs and actual Frechet derivative locality.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace ContDiff Topology NNReal

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem boundaryBarrier_profile_value_bounds (A k ρ : ℝ) (hA : 0 ≤ A) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) :
    0 ≤ A*(1-Real.exp (-k*ρ)) ∧ A*(1-Real.exp (-k*ρ)) ≤ A*k*ρ := by
  have he : Real.exp (-k*ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hl := Real.add_one_le_exp (-k*ρ)
  constructor
  · exact mul_nonneg hA (sub_nonneg.mpr he)
  · have hh : 1-Real.exp (-k*ρ) ≤ k*ρ := by linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hA

theorem actual_boundary_barrier_value_le_linear_distance
    (f ρ : E → ℝ) (A k B r : ℝ) (Q x : E)
    (hA : 0 ≤ A) (hk : 0 ≤ k) (hB : 0 ≤ B)
    (K : ℝ≥0) (hK : LipschitzWith K ρ) (hρQ : ρ Q=0) (hρx : 0 ≤ ρ x)
    (hr : dist x Q ≤ r) :
    boundaryBarrierFunction (boundaryQuadraticAugmentation f B Q) ρ A k x-f x ≤
      (B*r+A*k*(K : ℝ))*dist x Q := by
  have hprof := (boundaryBarrier_profile_value_bounds A k (ρ x) hA hk hρx).2
  have hdist : ρ x ≤ (K : ℝ)*dist x Q := by
    have hh := hK.dist_le_mul x Q
    rw [Real.dist_eq,hρQ,sub_zero] at hh
    exact (le_abs_self _).trans hh
  have hs : B*dist x Q^2 ≤ B*r*dist x Q := by
    have hh := mul_le_mul_of_nonneg_right hr (dist_nonneg : 0 ≤ dist x Q)
    nlinarith only [mul_le_mul_of_nonneg_left hh hB]
  have hp := mul_le_mul_of_nonneg_left hdist (mul_nonneg hA hk)
  simp only [boundaryBarrierFunction,boundaryQuadraticAugmentation,← dist_eq_norm]
  nlinarith only [hs,hprof,hp]

theorem actual_boundary_barrier_lateral_domination
    (f ρ : E → ℝ) (A k B r M : ℝ) (Q x : E)
    (hA : 0 ≤ A) (hk : 0 ≤ k) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hf : -M ≤ f x) (hρx : 0 ≤ ρ x) (hx : r ≤ dist x Q) (hBsize : 2*M ≤ B*r^2) :
    M ≤ boundaryBarrierFunction (boundaryQuadraticAugmentation f B Q) ρ A k x := by
  have hprof := (boundaryBarrier_profile_value_bounds A k (ρ x) hA hk hρx).1
  have hs : B*r^2 ≤ B*dist x Q^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hx 2) hB
  simp only [boundaryBarrierFunction,boundaryQuadraticAugmentation,← dist_eq_norm]
  linarith

def boundaryBarrierPatch (η v : E → ℝ) (M : ℝ) (x : E) : ℝ :=
  η x*v x+(1-η x)*M

theorem boundaryBarrierPatch_contDiff (η v : E → ℝ) (M : ℝ)
    (hη : ContDiff ℝ ∞ η) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (boundaryBarrierPatch η v M) := by
  unfold boundaryBarrierPatch
  fun_prop

theorem boundaryBarrierPatch_lower_of_dominating_value (η v : E → ℝ) (M : ℝ) (x : E)
    (hη : 0 ≤ η x) (hv : M ≤ v x) : M ≤ boundaryBarrierPatch η v M x := by
  have hh := mul_nonneg hη (sub_nonneg.mpr hv)
  dsimp only [boundaryBarrierPatch]
  nlinarith only [hh]

theorem boundaryBarrierPatch_dominates_boundary_value (η v : E → ℝ) (M f : ℝ) (x : E)
    (hη : 0 ≤ η x) (hη1 : η x ≤ 1) (hv : f ≤ v x) (hM : f ≤ M) :
    f ≤ boundaryBarrierPatch η v M x := by
  have hh1 := mul_nonneg hη (sub_nonneg.mpr hv)
  have hh2 := mul_nonneg (sub_nonneg.mpr hη1) (sub_nonneg.mpr hM)
  dsimp only [boundaryBarrierPatch]
  nlinarith only [hh1,hh2]

theorem gradient_eq_of_eventuallyEq (f g : E → ℝ) (x : E) (heq : f =ᶠ[𝓝 x] g) :
    gradient f x=gradient g x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient,toDual_gradient,heq.fderiv_eq]

theorem actual_weighted_capped_divergence_congr_on_open {n : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (f g b : EuclideanSpace ℝ (Fin n) → ℝ) (heq : EqOn f g O)
    (p ε L : ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ O) :
    Profile.euclideanDivergence (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient f y)) x=
      Profile.euclideanDivergence (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient g y)) x := by
  have hgrad : EqOn (gradient f) (gradient g) O := by
    intro y hy
    apply gradient_eq_of_eventuallyEq f g y
    filter_upwards [hO.mem_nhds hy] with z hz
    exact heq hz
  unfold Profile.euclideanDivergence
  apply Finset.sum_congr rfl
  intro i _
  have hcoord : (fun y => (Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient f y)) i)
      =ᶠ[𝓝 x] fun y => (Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient g y)) i := by
    filter_upwards [hO.mem_nhds hx] with y hy
    rw [hgrad hy]
  rw [hcoord.fderiv_eq]

end WeightedCalderon.CriticalRegularity
