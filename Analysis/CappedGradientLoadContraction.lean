module

public import CappedForcingDerivative
public import CriticalSobolevHessian
public import CriticalLogCoefficientBounds

/-!
# Exact contraction of the true differentiated logarithmic forcing

The contraction against the actual weak gradient contains precisely a
bounded drift term and the true classical Hessian of the prescribed log
weight. The unknown is only H2 locally. All source derivatives are the
proved weak derivative rows, not supplied pointwise derivatives.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem euclidean_weighted_column_inner {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (a : EuclideanSpace ℝ (Fin n)) (b : E) :
    (∑ k : Fin n, a k * ⟪H (EuclideanSpace.single k 1), b⟫_ℝ) = ⟪H a, b⟫_ℝ := by
  classical
  have hvec : (∑ k : Fin n, a k • EuclideanSpace.single k 1) = a := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  have hsum : (∑ k : Fin n, a k • H (EuclideanSpace.single k 1)) = H a := by
    simpa only [map_sum, map_smul] using congrArg H hvec
  rw [← hsum, sum_inner]
  simp only [real_inner_smul_left]

theorem actual_log_hessian_basis_coordinate {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (x : EuclideanSpace ℝ (Fin n)) (k i : Fin n) :
    (fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)) i =
      PDE.partialDeriv k (PDE.partialDeriv i b) x := by
  have hg := PDE.Analysis.contDiff_top_gradient hb
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have heq : (fun y => (gradient b y) i) = PDE.partialDeriv i b :=
    funext fun y => PDE.gradient_apply_eq_partialDeriv b y i
  have hd : HasFDerivAt (PDE.partialDeriv i b)
      (P.comp (fderiv ℝ (gradient b) x)) x := by
    rw [← heq]
    exact P.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt
  have hval := congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => A (EuclideanSpace.single k 1)) hd.fderiv
  simpa only [PDE.partialDeriv, ContinuousLinearMap.comp_apply, P] using! hval.symm

theorem actual_capped_forcing_gradient_contraction_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 Ω) (F : WkpSpaceOn n 1 2 Ω)
    (hF : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ) :
    ∀ᵐ x ∂domainMeasure n Ω,
      (∑ k : Fin n,
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k *
          wkpCoordinateCLM (singleDerivIndex n k) F x) =
      ⟪cappedRegularizedTensor p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (weakHessianMap W x (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)),
        gradient b x⟫_ℝ +
      ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
        fderiv ℝ (gradient b) x (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)⟫_ℝ := by
  classical
  have hderiv := ae_all_iff.mpr fun k : Fin n =>
    capped_log_forcing_derivative_ae hΩ hΩb p ε L hp hε hL b hb hbc W F hF k
  filter_upwards [hderiv] with x hx
  let a := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let A := cappedRegularizedFlux p 1 ε L a
  let T := cappedRegularizedTensor p 1 ε L a
  let H := weakHessianMap W x
  let C := fderiv ℝ (gradient b) x
  have hrow (k : Fin n) : wkpCoordinateCLM (singleDerivIndex n k) F x =
      ⟪T (H (EuclideanSpace.single k 1)), gradient b x⟫_ℝ +
        ⟪A, C (EuclideanSpace.single k 1)⟫_ℝ := by
    rw [hx k]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hC := actual_log_hessian_basis_coordinate b hb x k i
    have hH := weakHessianMap_single W x k
    change (C (EuclideanSpace.single k 1)) i = _ at hC
    change H (EuclideanSpace.single k 1) = _ at hH
    rw [hC, hH, PDE.gradient_apply_eq_partialDeriv,
      (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL a).fderiv]
    ring
  change (∑ k : Fin n, a k * wkpCoordinateCLM (singleDerivIndex n k) F x) =
    ⟪T (H a), gradient b x⟫_ℝ + ⟪A, C a⟫_ℝ
  simp_rw [hrow, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · exact euclidean_weighted_column_inner (T.comp H) a (gradient b x)
  · simpa only [real_inner_comm] using euclidean_weighted_column_inner C a A


end WeightedCalderon.CriticalRegularity
