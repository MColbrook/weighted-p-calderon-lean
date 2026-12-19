module

public import CappedWeightedRelativeLevelCoefficient
public import NativeSuperlevelCoefficient

/-!
# Actual coefficient agreement on signed, amplitude-normalized derivative levels

The true scalar native coordinate is s/mu times a component of the true
vector weak gradient, with |s|<=1. A genuine cap |q|<=mu and level t>=theta
put every positive-part point in theta*mu<=|q|<=mu. Thus the literal
weighted normalized Jacobian agrees with its actual uniform clipped
field exactly where the positive-part derivative can be nonzero.
No unknown continuity, smoothness or level estimate is assumed.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem capped_relative_coefficients_agree_on_signed_normalized_superlevel {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (domainMeasure n V)]
    (p μ ε L θ α t s : ℝ) (hμ : 0 < μ) (ht : θ ≤ t) (hs : |s| ≤ 1)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : WkpSpaceOn n 1 2 V) (k : Fin n)
    (hcomponent : (wkpBaseCoordinateCLM u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => (s/μ)*g x k)
    (hcap : ∀ᵐ x ∂domainMeasure n V, ‖g x‖ ≤ μ)
    (A B : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) (g x) i j)
    (hB : ∀ i j, (B i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*cappedRelativeLevelMatrixEntry p μ ε L θ α (g x) i j) :
    ∀ i j, ∀ᵐ x ∂domainMeasure n V,
      0 < wkpBaseCoordinateCLM (u-wkpConstant t) x → A i j x=B i j x := by
  have hshift : (wkpBaseCoordinateCLM (u-wkpConstant t) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => wkpBaseCoordinateCLM u x-t := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM u) (wkpBaseCoordinateCLM (wkpConstant (n := n) (p := 2) (Ω := V) t)),
      wkpConstant_base_ae (n := n) (p := 2) (Ω := V) t] with x hx hc
    simpa only [Pi.sub_apply,hc] using hx
  intro i j
  filter_upwards [hcomponent,hshift,hcap,hA i j,hB i j] with x hu hz hc ha hb hpos
  have hcoord : s*g x k ≤ ‖g x‖ := by
    calc
      s*g x k ≤ |s*g x k| := le_abs_self _
      _ = |s| * |g x k| := abs_mul _ _
      _ ≤ 1 * |g x k| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ ‖g x‖ := by simpa only [one_mul,Real.norm_eq_abs] using PiLp.norm_apply_le (g x) k
  have hlevel : θ*μ ≤ ‖g x‖ ∧ ‖g x‖ ≤ μ := by
    rw [hz,hu] at hpos
    have hp : t < (s*g x k)/μ := by
      apply sub_pos.mp at hpos
      convert hpos using 1 <;> ring
    have hprod := (lt_div_iff₀ hμ).mp hp
    exact ⟨((mul_le_mul_of_nonneg_right ht hμ.le).trans hprod.le).trans hcoord,hc⟩
  rw [ha,hb,cappedRelativeLevelMatrixEntry,ite_eq_left hlevel]


end WeightedCalderon.CriticalRegularity
