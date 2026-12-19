module
public import OwnProjectedAffineValue
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! Genuine AE own-centre affine values for the ACTUAL measurable weak base.
A bounded scalar representative is CONSTRUCTED by an actual pointwise conditional;
it agrees a.e. with the given u on the true ball. The proved pointwise tolerance
then gives the claimed affine bound for the ORIGINAL u a.e. No continuity,
Holder bound, PDE equation or value-to-gradient certificate is assumed.
Codex AI, reusing the attributed own-affine proof. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_ae_own_projected_affine_value_tolerance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (P : E →L[ℝ] E) (A η : ℝ) (hA : 0<A) (hη : 0<η) :
    ∃ δ Cscale : ℝ,0<δ ∧ δ<1 ∧ 0<Cscale ∧
      ∀ (ν : Measure E) (u : E → ℝ) (x : E) (r amp : ℝ),
      0<r → 0<amp → r≤amp/Cscale →
      (∀ᵐ y ∂ν.restrict (ball x r),‖u y-f (P y)‖≤δ*amp*A*r) →
      ∀ᵐ y ∂ν.restrict (ball x r),
        ‖u y-f (P x)-((fderiv ℝ f (P x)).comp P) (y-x)‖≤η*amp*r := by
  classical
  obtain ⟨δ,Cscale,hδ,hδ1,hCscale,hUniform⟩ :=
    exists_uniform_own_projected_affine_value_tolerance f hf hfc P A η hA hη
  refine ⟨δ,Cscale,hδ,hδ1,hCscale,?_⟩
  intro ν u x r amp hr hamp hRadius hValue
  let Evalue : ℝ := δ*amp*A*r
  have hEvalue : 0≤Evalue := by dsimp only [Evalue];positivity
  let v : E → ℝ := fun y => if ‖u y-f (P y)‖≤Evalue then u y else f (P y)
  have hvBound : ∀ y∈ball x r,‖v y-f (P y)‖≤δ*amp*A*r := by
    intro y _hy
    by_cases h : ‖u y-f (P y)‖≤Evalue
    · simpa only [v,if_pos h] using h
    · simpa only [v,if_neg h,sub_self,norm_zero] using hEvalue
  have hAll := hUniform v x r amp hr hamp hRadius hvBound
  filter_upwards [hValue,ae_restrict_mem isOpen_ball.measurableSet] with y hy hyBall
  have hv : v y=u y := if_pos hy
  simpa only [hv] using hAll y hyBall

end WeightedCalderon.CriticalRegularity
