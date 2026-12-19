module

public import CappedProjectedFluxSmallness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! True small projected STATE-primitive values at the original cap scale.
The integral is the actual projected capped flux along a genuine affine
state line. Actual attained upper/projection bands imply its norm bound
for both signs of the endpoint. The outside constant precedes every cap,
amplitude and shrink factor. This does not presume or construct geometric
normal alignment; that must be proved for the actual boundary chart.
No boundary trace, PDE estimate or gradient modulus follows here.
Reuse attributed all-p projected flux bound and pinned Bochner integral.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_capped_projected_state_primitive_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p B : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ P : E→L[ℝ]E,‖P‖≤1 → ∀ a b : E,∀ s : ℝ,
      (∀ t∈Set.uIcc (0 : ℝ) s,‖a+t • b‖≤μ) →
      (∀ t∈Set.uIcc (0 : ℝ) s,‖P (a+t • b)‖≤δ*μ) →
        ‖∫ t in (0 : ℝ)..s,P (cappedRegularizedFlux p 1 ε L (a+t • b))‖≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ*|s| := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_capped_projected_flux_smallness (E := E) p B hp
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 P hP a b s hstate hprojected
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := s)
    (C := C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ)
    (f := fun t : ℝ => P (cappedRegularizedFlux p 1 ε L (a+t • b)))
    (fun t ht => hbound μ ε L δ hμ hμB hε hL hδ hδ1 P hP (a+t • b)
      (hstate t ⟨ht.1.le,ht.2⟩) (hprojected t ⟨ht.1.le,ht.2⟩))
  simpa only [sub_zero] using hh

theorem exists_uniform_capped_projected_state_primitive_quadratic_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p B D : ℝ) (hp : 1<p) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ P : E→L[ℝ]E,‖P‖≤1 → ∀ a b : E,∀ s : ℝ,
      |s|≤D*μ →
      (∀ t∈Set.uIcc (0 : ℝ) s,‖a+t • b‖≤μ) →
      (∀ t∈Set.uIcc (0 : ℝ) s,‖P (a+t • b)‖≤δ*μ) →
        ‖∫ t in (0 : ℝ)..s,P (cappedRegularizedFlux p 1 ε L (a+t • b))‖≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ^2 := by
  obtain ⟨Cf,hCf,hbound⟩ :=
    exists_uniform_capped_projected_state_primitive_bound (E := E) p B hp
  refine ⟨Cf*D,mul_pos hCf hD,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 P hP a b s hs hstate hprojected
  have hσ : 0≤(ε+μ^2)^((p-2)/2) := Real.rpow_nonneg (by positivity) _
  have hδpow : 0≤δ^(min 1 (p-1)) := Real.rpow_nonneg hδ _
  calc
    _ ≤ Cf*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ*|s| :=
      hbound μ ε L δ hμ hμB hε hL hδ hδ1 P hP a b s hstate hprojected
    _ ≤ Cf*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ*(D*μ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Cf*D)*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ^2 := by ring

end WeightedCalderon.CriticalRegularity
