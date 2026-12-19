module

public import WholeVectorObservations
public import JointBoundApproximation
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-!
# Actual vector Hm density with the source's exact joint Euclidean bound

Finite scalar graph density is reused from PDEAtlas Team at the pinned
commit, Apache-2.0. The approximants are actual smooth compact tests.
A proved common normalization preserves the joint Euclidean L-infinity
bound without changing the Sobolev limit.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions Topology

noncomputable section

variable {n l m : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem smoothVectorSobolev_base_ae (f : Fin l → CompactScalar n) :
    wholeVectorBase (smoothVectorSobolev m f) =ᵐ[volume] smoothVectorValue f := by
  have hi : ∀ i : Fin l, ∀ᵐ x ∂volume,
      wkpBaseCoordinateCLM
        (globalTestFunctionToWkpOn (n := n) (k := m) (p := (2 : ℝ≥0∞)) (Ω := univ) (f i)) x =
      f i x := by
    intro i
    simpa only [domainMeasure, Measure.restrict_univ, baseIndex_toList,
      PDE.iteratedPartialDeriv] using!
        globalTestFunctionToWkpOn_coordinate_ae
          (n := n) (k := m) (p := (2 : ℝ≥0∞)) (Ω := univ) (f i) (baseIndex n m)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact PiLp.ext (fun i => hx i)

theorem wholeVectorInfinityCLM_smooth_norm
    (hm : (n : ℝ) < 2 * (m : ℝ)) (f : Fin l → CompactScalar n) :
    ‖wholeVectorInfinityCLM hm (smoothVectorSobolev m f)‖ =
      lpNorm (smoothVectorValue f) ∞ volume := by
  rw [Lp.norm_def,
    eLpNorm_congr_ae ((wholeVectorInfinityCLM_ae hm _).trans (smoothVectorSobolev_base_ae f))]
  exact toReal_eLpNorm

theorem exists_smoothVector_approximation (U : WholeVectorHs n l m) :
    ∃ f : ℕ → Fin l → CompactScalar n,
      Tendsto (fun j => smoothVectorSobolev m (f j)) atTop (𝓝 U) := by
  have hex (i : Fin l) := globalApproximation_WkpSpace
    (Approximation.standardMollifier n) (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) m (U.ofLp i)
  choose f hf hcs ht using hex
  let ψ : ℕ → Fin l → CompactScalar n := fun j i =>
    ⟨f i j, hf i j, hcs i j, fun _ _ => mem_univ _⟩
  refine ⟨ψ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply tendsto_piLp_norm_of_forall (p := (2 : ℝ≥0∞)) (by norm_num)
  intro i
  simpa only [ψ, smoothVectorSobolev, globalTestFunctionToWkpOn] using! ht i

theorem exists_joint_bounded_smoothVector_approximation
    (hm : (n : ℝ) < 2 * (m : ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (U V : WholeVectorHs n l m)
    (hsmall : ‖wholeVectorInfinityCLM hm U‖ + ‖wholeVectorInfinityCLM hm V‖ ≤ δ) :
    ∃ f g : ℕ → Fin l → CompactScalar n,
      Tendsto (fun j => smoothVectorSobolev m (f j)) atTop (𝓝 U) ∧
      Tendsto (fun j => smoothVectorSobolev m (g j)) atTop (𝓝 V) ∧
      ∀ j, lpNorm (smoothVectorValue (f j)) ∞ volume +
        lpNorm (smoothVectorValue (g j)) ∞ volume ≤ δ := by
  obtain ⟨f,hf⟩ := exists_smoothVector_approximation U
  obtain ⟨g,hg⟩ := exists_smoothVector_approximation V
  obtain ⟨f',g',hf',hg',hbound⟩ := exists_joint_bounded_core_approximation
    (smoothVectorSobolevLinear (n := n) (l := l) m)
      (wholeVectorInfinityCLM (n := n) (l := l) hm) δ hδ U V hsmall f g hf hg
  refine ⟨f',g',hf',hg',fun j => ?_⟩
  have hb := hbound j
  change ‖wholeVectorInfinityCLM hm (smoothVectorSobolev m (f' j))‖ +
    ‖wholeVectorInfinityCLM hm (smoothVectorSobolev m (g' j))‖ ≤ δ at hb
  simpa only [wholeVectorInfinityCLM_smooth_norm] using hb


end

end WeightedCalderon.Nonlinear
