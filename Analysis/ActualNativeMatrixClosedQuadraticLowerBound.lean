module
public import ActualNativeNormalClosedLowerBound
import Mathlib.Tactic
/-! The actual native quadratic lower law has its literal EVERY-point
closed-upper reading for a continuous coefficient matrix. This uses genuine
open AE/continuity and true halfball closure, never Lp evaluation at the
boundary. Codex AI; attributed generalization of Root's normal readout. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))
local notation "Ω" => HalfSpace.upper (m+1)

theorem actual_native_matrix_closed_quadratic_lower_bound
    (B : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ Ω) (c : ℝ)
    (hUE : AEUniformlyElliptic B c)
    (a : Fin (m+1)→Fin (m+1)→E→ℝ)
    (ha : ∀ i j,Continuous (a i j))
    (hB : ∀ i j,(B i j : E→ℝ)=ᵐ[domainMeasure (m+1) Ω] a i j) :
    ∀ x∈{x : E | 0≤x (Fin.last m)},∀ ξ : Fin (m+1)→ℝ,
      c*∑ i,ξ i*ξ i≤∑ i,∑ j,a i j x*ξ j*ξ i := by
  classical
  intro x hx ξ
  let q (y : E) := (∑ i,∑ j,a i j y*ξ j*ξ i)-c*∑ i,ξ i*ξ i
  let f (y : E) := min (q y) 0
  have hq : Continuous q := by
    apply Continuous.sub _ continuous_const
    apply continuous_finset_sum
    intro i hi
    apply continuous_finset_sum
    intro j hj
    exact ((ha i j).mul continuous_const).mul continuous_const
  have hf : Continuous f := hq.min continuous_const
  have hAll := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hB i))
  have hAE : f =ᵐ[volume.restrict Ω] (fun _ : E => (0 : ℝ)) := by
    filter_upwards [hUE.2,hAll] with y hy hb
    have hl := hy ξ
    simp_rw [hb] at hl
    exact min_eq_right (sub_nonneg.mpr hl)
  have hOpen : IsOpen Ω := HalfSpace.isOpen_upper (m+1)
  have hEq := MeasureTheory.Measure.eqOn_open_of_ae_eq hAE hOpen
    hf.continuousOn (continuous_const : Continuous (fun _ : E => (0 : ℝ))).continuousOn
  have hCl := hEq.closure hf (continuous_const : Continuous (fun _ : E => (0 : ℝ)))
  have hxClLocal : x∈closure (Ω∩ball x (1 : ℝ)) := by
    simpa only [inter_comm] using
      actual_open_ball_closed_upper_subset_halfball_closure x (1 : ℝ)
        ⟨mem_ball_self (by norm_num),hx⟩
  have hxCl : x∈closure Ω := (closure_mono inter_subset_left) hxClLocal
  have hz : min (q x) 0=0 := hCl hxCl
  by_contra hn
  have hneg : q x<0 := sub_neg.mpr (lt_of_not_ge hn)
  rw [min_eq_left hneg.le] at hz
  linarith
end WeightedCalderon.CriticalRegularity
