module
public import ActualRelativeScalarSuccessor
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Topology.MetricSpace.Holder

/-! SAME-scalar successor with the actual top-jet Holder bound.
An actual ambient Ck VECTOR reading of the literal gradient is sufficient:
it need not be a gradient outside the true relative set. Riesz postcomposition
and actual right currying identify the literal within (k+1)-jet, isometrically.
No arbitrary vector integration or higher scalar regularity is assumed.
Codex AI; Mathlib actual Frechet successor, unique within derivatives,
Riesz isometry and multilinear currying reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def actualScalarGradientTensorSuccessor (k : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => E) ℝ :=
  (continuousMultilinearCurryRightEquiv' ℝ k E ℝ).symm
    (ContinuousLinearMap.compContinuousMultilinearMap
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap T)

theorem actualScalarGradientTensorSuccessor_dist (k : ℕ)
    (T U : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E) :
    dist (actualScalarGradientTensorSuccessor k T)
      (actualScalarGradientTensorSuccessor k U)=dist T U := by
  let L : E→L[ℝ] (E→L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hSub : L.compContinuousMultilinearMap T-L.compContinuousMultilinearMap U=
      L.compContinuousMultilinearMap (T-U) := by
    ext m
    simp only [ContinuousMultilinearMap.sub_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,map_sub]
  let J := (continuousMultilinearCurryRightEquiv' ℝ k E ℝ).symm
  change dist (J (L.compContinuousMultilinearMap T))
    (J (L.compContinuousMultilinearMap U))=dist T U
  rw [J.dist_map,dist_eq_norm,dist_eq_norm,hSub]
  exact (InnerProductSpace.toDual ℝ E).toLinearIsometry.norm_compContinuousMultilinearMap (T-U)

theorem actual_relative_scalar_successor_within_jet
    (S : Set E) (hS : UniqueDiffOn ℝ S) (k : ℕ)
    (w : E→ℝ) (hw : ContDiff ℝ 1 w)
    (G : E→E) (hG : ContDiff ℝ k G)
    (hAgree : EqOn G (gradient w) S) (x : E) (hx : x∈S) :
    iteratedFDerivWithin ℝ (k+1) w S x=
      actualScalarGradientTensorSuccessor k (iteratedFDeriv ℝ k G x) := by
  let L : E→L[ℝ] (E→L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hDerivative : EqOn (fderivWithin ℝ w S) (L ∘ G) S := by
    intro y hy
    calc
      fderivWithin ℝ w S y=fderiv ℝ w y :=
        (hw.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hS y hy)
      _=L (G y) := by
        dsimp only [L]
        rw [hAgree hy]
        exact ((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ w y)).symm
  rw [iteratedFDerivWithin_succ_eq_comp_right hS hx]
  change (continuousMultilinearCurryRightEquiv' ℝ k E ℝ).symm
      (iteratedFDerivWithin ℝ k (fderivWithin ℝ w S) S x)=_
  rw [iteratedFDerivWithin_congr hDerivative hx k,
    L.iteratedFDerivWithin_comp_left hG.contDiffAt.contDiffWithinAt hS hx (le_refl _),
    iteratedFDerivWithin_eq_iteratedFDeriv hS hG.contDiffAt hx]
  rfl

theorem actual_relative_scalar_successor_with_top_holder
    (S : Set E) (hS : UniqueDiffOn ℝ S) (k : ℕ)
    (w : E→ℝ) (hw : ContDiff ℝ 1 w)
    (G : E→E) (hG : ContDiff ℝ k G)
    (hAgree : EqOn G (gradient w) S)
    (K : Set E) (hKS : K⊆S) (C a : NNReal)
    (hHolder : HolderOnWith C a (iteratedFDeriv ℝ k G) K) :
    ContDiffOn ℝ (k+1) w S ∧
      HolderOnWith C a (iteratedFDerivWithin ℝ (k+1) w S) K := by
  have hJet := actual_relative_scalar_successor_within_jet S hS k w hw G hG hAgree
  refine ⟨?_,?_⟩
  · intro x hx
    apply actual_relative_scalar_successor_of_actual_gradient S x hx k w hw G
      hG.contDiffAt.contDiffWithinAt
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hAgree hy
  · intro x hx y hy
    have hDist :
        dist (iteratedFDerivWithin ℝ (k+1) w S x)
          (iteratedFDerivWithin ℝ (k+1) w S y)=
        dist (iteratedFDeriv ℝ k G x) (iteratedFDeriv ℝ k G y) := by
      rw [hJet x (hKS hx),hJet y (hKS hy)]
      exact actualScalarGradientTensorSuccessor_dist k _ _
    rw [edist_dist,hDist,←edist_dist]
    exact hHolder x hx y hy

end WeightedCalderon.CriticalRegularity
