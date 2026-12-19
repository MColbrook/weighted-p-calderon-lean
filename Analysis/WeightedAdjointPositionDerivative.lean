module

public import CappedChartStateDerivative
public import CompactPositionJets
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Actual position derivative of a weighted adjoint flux transform.
The three displayed terms come from the weight, the outer adjoint, and
the physical gradient map. This is genuine Frechet calculus, with the
state held fixed; no position-derivative formula is assumed. The later
chart application supplies its actual compact C1 jet budgets.
Reuse attributed Mathlib continuous-bilinear evaluation, adjoint linear
isometry, scalar product, and chain rules. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem fderiv_weighted_adjoint_flux_position {n : ℕ}
    (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y z v : EuclideanSpace ℝ (Fin n))
    (hS : DifferentiableAt ℝ S y) (hM : DifferentiableAt ℝ M y)
    (hJ : DifferentiableAt ℝ J (M y z)) :
    fderiv ℝ (fun x => S x • (M x).adjoint (J (M x z))) y v =
      (fderiv ℝ S y v) • (M y).adjoint (J (M y z)) +
      S y • ((fderiv ℝ M y v).adjoint (J (M y z)) +
        (M y).adjoint (fderiv ℝ J (M y z) ((fderiv ℝ M y v) z))) := by
  let adj : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have ha := adj.hasFDerivAt.comp y hM.hasFDerivAt
  have hq := hM.hasFDerivAt.clm_apply (hasFDerivAt_const z y)
  have hj := hJ.hasFDerivAt.comp y hq
  have houter := ha.clm_apply hj
  have hd := hS.hasFDerivAt.smul houter
  change HasFDerivAt (fun x => S x • (M x).adjoint (J (M x z))) _ y at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,zero_add,
    add_zero,Function.comp_apply,adj,map_zero,map_add,smul_add]
  change S y • (M y).adjoint (fderiv ℝ J (M y z) ((fderiv ℝ M y v) z)) +
      S y • (fderiv ℝ M y v).adjoint (J (M y z)) +
      (fderiv ℝ S y v) • (M y).adjoint (J (M y z)) =
    (fderiv ℝ S y v) • (M y).adjoint (J (M y z)) +
      (S y • (fderiv ℝ M y v).adjoint (J (M y z)) +
        S y • (M y).adjoint (fderiv ℝ J (M y z) ((fderiv ℝ M y v) z)))
  abel

end WeightedCalderon.CriticalRegularity
