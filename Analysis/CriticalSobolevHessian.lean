module

public import CappedGradientEnergy
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Flux

/-!
# The actual symmetric weak Hessian of an H2 unknown

This assembles a continuous linear map at almost every point from the
true weak gradient rows, proves symmetry by genuine weak-derivative
commutation, and records the transpose identity used by radial gradient
tests. No pointwise second derivative or classical representative of the
unknown is assumed.
Reuse: PDEAtlas Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258, actual Sobolev row commutation.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def weakHessianMap {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 Ω) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, (innerSL ℝ (EuclideanSpace.single i 1)).smulRight
    (wkpGradientCLM (partialDerivCLM i W) x)

theorem weakHessianMap_apply {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 Ω) (x v : EuclideanSpace ℝ (Fin n)) :
    weakHessianMap W x v = ∑ i : Fin n, v i • wkpGradientCLM (partialDerivCLM i W) x := by
  simp only [weakHessianMap, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

theorem weakHessianMap_single {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 Ω) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    weakHessianMap W x (EuclideanSpace.single i 1) =
      wkpGradientCLM (partialDerivCLM i W) x := by
  rw [weakHessianMap_apply]
  simp [EuclideanSpace.single, Pi.single_apply]

theorem weakHessian_coordinates_symmetric_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 Ω) :
    ∀ᵐ x ∂domainMeasure n Ω, ∀ i j : Fin n,
      (wkpGradientCLM (partialDerivCLM i W) x) j =
        (wkpGradientCLM (partialDerivCLM j W) x) i := by
  have hrows := ae_all_iff.mpr fun k : Fin n => wkpGradientCLM_apply_ae (partialDerivCLM k W)
  filter_upwards [hrows] with x hx
  intro i j
  rw [hx i j, hx j i]
  change W.val (derivativeWordIndex [i] _ (singleDerivIndex n j)) x =
    W.val (derivativeWordIndex [j] _ (singleDerivIndex n i)) x
  rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) i j (by norm_num)]

theorem weakHessianMap_symmetric_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 Ω) :
    ∀ᵐ x ∂domainMeasure n Ω, ∀ v w : EuclideanSpace ℝ (Fin n),
      ⟪weakHessianMap W x v, w⟫_ℝ = ⟪v, weakHessianMap W x w⟫_ℝ := by
  filter_upwards [weakHessian_coordinates_symmetric_ae W] with x hx
  intro v w
  simp only [weakHessianMap_apply, sum_inner, inner_sum, real_inner_smul_left,
    inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hx i j]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem cappedRegularizedTensor_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p γ ε L : ℝ) (a v w : E) :
    ⟪cappedRegularizedTensor p γ ε L a v, w⟫_ℝ =
      ⟪v, cappedRegularizedTensor p γ ε L a w⟫_ℝ := by
  simp only [cappedRegularizedTensor, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    real_inner_comm v a]
  ring

theorem symmetric_map_transpose_coordinates {n : ℕ}
    (H S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hH : ∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ)
    (hS : ∀ v w, ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ) (i k : Fin n) :
    (S (H (EuclideanSpace.single i 1))) k = (H (S (EuclideanSpace.single k 1))) i := by
  calc
    _ = ⟪S (H (EuclideanSpace.single i 1)), EuclideanSpace.single k 1⟫_ℝ := by simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    _ = ⟪H (EuclideanSpace.single i 1), S (EuclideanSpace.single k 1)⟫_ℝ := hS _ _
    _ = ⟪EuclideanSpace.single i 1, H (S (EuclideanSpace.single k 1))⟫_ℝ := hH _ _
    _ = _ := by simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul]


end WeightedCalderon.CriticalRegularity
