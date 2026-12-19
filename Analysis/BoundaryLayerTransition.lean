module

public import WeakProblem
public import PDE.Spaces.Sobolev.Boundary.Flux.Graph.WeightedCollar
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Genuine smooth boundary-layer cutoffs and the exact continuous graph
collar limit for their transverse derivative. The cutoff is the pinned
Mathlib smoothTransition, not a supplied normal-trace approximation. The
unit integral of its derivative is kernel-proved by the real fundamental
theorem of calculus. PDEAtlas weighted slab/graph limits retain their
original Apache-2.0 authorship and have been rechecked at Lean4.35.0.
No weak flux identity or normal-flux conclusion is assumed or proved in
this preparatory calculus module. Author: Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open SobolevSpace.Boundary.Flux.Graph
open scoped ContDiff Topology

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def boundaryLayerCutoff (h t : ℝ) : ℝ := 1 - Real.smoothTransition (t/h)

 theorem boundaryLayerCutoff_contDiff (h : ℝ) : ContDiff ℝ ∞ (boundaryLayerCutoff h) :=
  contDiff_const.sub ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).comp
    (contDiff_id.div_const h))

 theorem boundaryLayerCutoff_bounds (h t : ℝ) : 0 ≤ boundaryLayerCutoff h t ∧ boundaryLayerCutoff h t ≤ 1 := by
  dsimp only [boundaryLayerCutoff]
  constructor <;> linarith [Real.smoothTransition.le_one (t/h),Real.smoothTransition.nonneg (t/h)]

 theorem boundaryLayerCutoff_zero_of_thickness_le {h t : ℝ} (hh : 0 < h) (ht : h ≤ t) :
    boundaryLayerCutoff h t = 0 := by
  rw [boundaryLayerCutoff,Real.smoothTransition.one_of_one_le ((le_div_iff₀ hh).mpr (by simpa using ht)),sub_self]

 theorem transition_derivative_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hm : IsLocalMin Real.smoothTransition t := Filter.Eventually.of_forall (fun s ↦ by
    rw [Real.smoothTransition.zero_of_nonpos ht]
    exact Real.smoothTransition.nonneg s)
  exact hm.deriv_eq_zero

 theorem transition_derivative_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hm : IsLocalMax Real.smoothTransition t := Filter.Eventually.of_forall (fun s ↦ by
    rw [Real.smoothTransition.one_of_one_le ht]
    exact Real.smoothTransition.le_one s)
  exact hm.deriv_eq_zero

 theorem boundaryLayerCutoff_hasDerivAt (h t : ℝ) :
    HasDerivAt (boundaryLayerCutoff h) (-(deriv Real.smoothTransition (t/h) / h)) t := by
  have hd := (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable
    (by simp) (t/h)).hasDerivAt.comp t ((hasDerivAt_id t).div_const h)).const_sub 1
  change HasDerivAt (fun s : ℝ ↦ 1 - Real.smoothTransition (s/h))
    (-(deriv Real.smoothTransition (t/h) / h)) t
  simpa only [Function.comp_def,id_eq,one_div,div_eq_mul_inv,one_mul] using hd

 theorem integral_transition_derivative :
    (∫ s in (0 : ℝ)..1, deriv Real.smoothTransition s) = 1 := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (deriv Real.smoothTransition) := hs.continuous_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hs.differentiable (by simp) s).hasDerivAt) (hd.intervalIntegrable 0 1)]
  rw [Real.smoothTransition.one,Real.smoothTransition.zero,sub_zero]

 theorem tendsto_normalized_graph_transition_integral
    {m : ℕ} (A : Space (m+1) ≃L[ℝ] Space (m+1))
    {g : Space m → ℝ} (hg : Continuous g)
    {f : Space (m+1) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in {x | linearGraphHeight A g x ∈ Ioo 0 h},
      deriv Real.smoothTransition (linearGraphHeight A g x / h) * f x)
      (𝓝[>] 0) (𝓝 (|A.symm.toLinearMap.det| * ∫ y, f (linearGraphParametrization A g y))) := by
  have hw : Continuous (deriv Real.smoothTransition) :=
    (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous_deriv (by simp)
  simpa only [integral_transition_derivative,one_mul] using
    tendsto_normalized_linearGraphSlab_integral A hg hf hfc hw

end WeightedCalderon.WeakProblem
