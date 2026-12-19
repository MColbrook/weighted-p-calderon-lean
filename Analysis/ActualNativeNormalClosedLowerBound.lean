module
public import ActualClosedTangentScalarReading
public import NativeFiniteUpperEllipticMatrix
/-! A genuine continuous normal coefficient reading inherits the native
coercive lower bound at EVERY point of the TRUE closed upper halfspace.
The proof uses the actual AE quadratic law, true open positive Lebesgue
measure and continuity through the real halfball closure. It does not
evaluate an Lp class at a boundary point. Codex AI; attributed
Mathlib open AE/closure arguments and reviewed true halfball geometry. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))
local notation "Ω" => HalfSpace.upper (m+1)

theorem actual_native_normal_lower_bound_on_closed_upper
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ Ω) (c : ℝ)
    (hEll : AEUniformlyElliptic A c) (a : X → ℝ) (ha : Continuous a)
    (hA : (A (Fin.last m) (Fin.last m) : X → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] a) :
    ∀ x∈{x : X | 0 ≤ x (Fin.last m)},c ≤ a x := by
  classical
  have hLower : ∀ᵐ x ∂domainMeasure (m+1) Ω,c ≤ a x := by
    filter_upwards [hEll.2,hA] with x hx hax
    have hUnit := hx (Pi.single (Fin.last m) (1 : ℝ))
    simpa [Pi.single_apply,hax] using hUnit
  let f : X → ℝ := fun x => min (a x-c) 0
  have hf : Continuous f := (ha.sub continuous_const).min continuous_const
  have hAE : f =ᵐ[volume.restrict Ω] (fun _ : X => (0 : ℝ)) := by
    filter_upwards [hLower] with x hx
    exact min_eq_right (sub_nonneg.mpr hx)
  have hOpen : IsOpen Ω := HalfSpace.isOpen_upper (m+1)
  have hEq := MeasureTheory.Measure.eqOn_open_of_ae_eq hAE hOpen
    hf.continuousOn (continuous_const : Continuous (fun _ : X => (0 : ℝ))).continuousOn
  have hCl := hEq.closure hf (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  intro x hx
  have hxBall : x∈ball x (1 : ℝ) := mem_ball_self (by norm_num)
  have hxClLocal : x∈closure (Ω∩ball x (1 : ℝ)) := by
    simpa only [inter_comm] using
      actual_open_ball_closed_upper_subset_halfball_closure x (1 : ℝ) ⟨hxBall,hx⟩
  have hxCl : x∈closure Ω := (closure_mono inter_subset_left) hxClLocal
  have hZero : min (a x-c) 0=0 := hCl hxCl
  by_contra hn
  have hNeg : a x-c < 0 := sub_neg.mpr (lt_of_not_ge hn)
  rw [min_eq_left hNeg.le] at hZero
  linarith

end WeightedCalderon.CriticalRegularity
