module

public import ContinuousBallRange
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Genuine Holder bounds from actual continuous vector power ranges

The actual continuous representative upgrades each a.e. closed norm
range to an everywhere range on its true open ball. For two distinct
inner points the genuine ball of radius twice their distance fits inside
the given outer ball. Its proved oscillation bound gives the exact power
of the actual distance. The zero-distance branch and actual NNReal/ENNReal
Holder predicate are handled explicitly; no Holder certificate is input.
Reuse: Mathlib metric Holder predicates, positive-open-measure uniqueness
and real powers. New vector/ball assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem actual_holderOnWith_of_norm_distance_bound
    {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    (G : X → F) (S : Set X) (K γ : ℝ≥0)
    (hBound : ∀ x ∈ S,∀ y ∈ S,‖G x-G y‖ ≤ (K : ℝ)*dist x y^(γ : ℝ)) :
    HolderOnWith K γ G S := by
  intro x hx y hy
  have hreal : dist (G x) (G y) ≤ (K : ℝ)*dist x y^(γ : ℝ) := by
    simpa only [dist_eq_norm] using hBound x hx y hy
  rw [edist_nndist,edist_nndist,← ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg,← ENNReal.coe_mul]
  apply ENNReal.coe_le_coe.mpr
  exact_mod_cast hreal

theorem continuous_power_ranges_give_actual_holder {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (G : EuclideanSpace ℝ (Fin n) → F) (z : EuclideanSpace ℝ (Fin n))
    (R C : ℝ) (γ : ℝ≥0) (hR : 0 < R) (hC : 0 ≤ C)
    (hG : ContinuousOn G (ball z R))
    (hRange : ∀ w ∈ ball z (R/2),∀ r : ℝ,0 < r → r ≤ R/2 →
      ∃ c : F,∀ᵐ x ∂volume.restrict (ball w r),‖G x-c‖ ≤ C*r^(γ : ℝ)) :
    ∃ K : ℝ≥0,(K : ℝ)=2*C*(2 : ℝ)^(γ : ℝ) ∧ HolderOnWith K γ G (ball z (R/8)) := by
  let K : ℝ≥0 := ⟨2*C*(2 : ℝ)^(γ : ℝ),by positivity⟩
  refine ⟨K,rfl,actual_holderOnWith_of_norm_distance_bound G (ball z (R/8)) K γ ?_⟩
  intro x hx y hy
  by_cases hxy : x=y
  · subst y
    simp only [sub_self,norm_zero,dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hxz : dist x z < R/8 := hx
  have hyz : dist y z < R/8 := hy
  have hDist : dist x y < R/4 := by
    have htriangle := dist_triangle x z y
    rw [dist_comm z y] at htriangle
    linarith
  have hxhalf : x ∈ ball z (R/2) := ball_subset_ball (by linarith) hx
  obtain ⟨c,hcap⟩ := hRange x hxhalf (2*dist x y) (by linarith) (by linarith)
  have hSub : ball x (2*dist x y) ⊆ ball z R := ball_subset_ball' (by linarith)
  have hOsc := continuousOn_ball_oscillation_of_ae_range G x (2*dist x y) (hG.mono hSub)
    c (C*(2*dist x y)^(γ : ℝ)) hcap
  have hxball : x ∈ ball x (2*dist x y) := mem_ball_self (by linarith)
  have hyball : y ∈ ball x (2*dist x y) := by
    change dist y x < 2*dist x y
    rw [dist_comm y x]
    linarith
  calc
    ‖G x-G y‖ ≤ 2*(C*(2*dist x y)^(γ : ℝ)) := hOsc x hxball y hyball
    _ = (K : ℝ)*dist x y^(γ : ℝ) := by
      change 2*(C*(2*dist x y)^(γ : ℝ))=(2*C*(2 : ℝ)^(γ : ℝ))*dist x y^(γ : ℝ)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le]
      ring


end WeightedCalderon.CriticalRegularity
