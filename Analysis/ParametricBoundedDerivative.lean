module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic

/-!
# Actual joint derivative of a norm-differentiable bounded-function family

AI-authored by Codex AI. This uses the pinned Mathlib
Fréchet derivative, supremum norm and finite-dimensional continuous-linear
mapping topology (Apache-2.0). The mixed error is estimated explicitly.
No inference from separate differentiability is used.
-/

@[expose] public section

noncomputable section

open Set Filter Asymptotics
open scoped Topology BoundedContinuousFunction

namespace WeightedCalderon.Parametric

variable {X E G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of the actual bounded-function-valued parameter family and
an actual spatial derivative give the full joint within derivative. -/
theorem boundedFamily_hasFDerivWithinAt
    {u : E → X →ᵇ G} {du : E →L[ℝ] (X →ᵇ G)}
    {dx : X →L[ℝ] G} {S : Set X} {Q : Set E} {x : X} {y : E}
    (hu : HasFDerivAt u du y)
    (hx : HasFDerivWithinAt (fun z => u y z) dx S x) :
    HasFDerivWithinAt (fun z : X × E => u z.2 z.1)
      (dx.coprod ((BoundedContinuousFunction.evalCLM (𝕜 := ℝ) x).comp du))
      (S ×ˢ Q) (x, y) := by
  let L : Filter (X × E) := 𝓝[S ×ˢ Q] (x, y)
  let T : X → E →L[ℝ] G := fun a =>
    (BoundedContinuousFunction.evalCLM (𝕜 := ℝ) a).comp du
  have hT : Continuous T := by
    apply continuous_clm_apply.mpr
    intro v
    change Continuous (fun a => du v a)
    exact (du v).continuous
  have hsp : HasFDerivWithinAt (fun z : X × E => u y z.1)
      (dx.comp (ContinuousLinearMap.fst ℝ X E)) (S ×ˢ Q) (x, y) :=
    hx.comp (x, y) hasFDerivAt_fst.hasFDerivWithinAt (fun z hz => hz.1)
  have hsrc : HasFDerivWithinAt (fun z : X × E => u z.2)
      (du.comp (ContinuousLinearMap.snd ℝ X E)) (S ×ˢ Q) (x, y) :=
    (hu.comp (x, y) hasFDerivAt_snd).hasFDerivWithinAt
  have hs : (fun z : X × E => u y z.1 - u y x - dx (z.1 - x))
      =o[L] (fun z => z - (x, y)) := by
    simpa [L, ContinuousLinearMap.comp_apply] using hsp.isLittleO
  have hp : (fun z : X × E =>
      (u z.2 - u y - du (z.2 - y)) z.1) =o[L] (fun z => z - (x, y)) := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hsrc.isLittleO.def hε] with z hz
    exact (BoundedContinuousFunction.norm_coe_le_norm _ z.1).trans hz
  have htend : Tendsto (fun z : X × E => ‖T z.1 - T x‖) L (𝓝 0) := by
    have ht : ContinuousAt (fun z : X × E => ‖T z.1 - T x‖) (x, y) :=
      ((hT.comp continuous_fst).sub continuous_const).norm.continuousAt
    simpa [L] using ht.tendsto.mono_left nhdsWithin_le_nhds
  have hc : (fun z : X × E => (T z.1 - T x) (z.2 - y))
      =o[L] (fun z => z - (x, y)) := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with z hz
    calc
      ‖(T z.1 - T x) (z.2 - y)‖ ≤ ‖T z.1 - T x‖ * ‖z.2 - y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖z.2 - y‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
      _ ≤ ε * ‖z - (x, y)‖ :=
        mul_le_mul_of_nonneg_left (norm_snd_le (z - (x, y))) hε.le
  apply HasFDerivWithinAt.of_isLittleO
  convert (hs.add hp).add hc using 1
  ext z
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.coe_sub, Pi.sub_apply, ContinuousLinearMap.sub_apply,
    Prod.fst_sub, Prod.snd_sub, T, BoundedContinuousFunction.evalCLM_apply]
  abel


end WeightedCalderon.Parametric
