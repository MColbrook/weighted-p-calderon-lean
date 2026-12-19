module

public import CappedNormalizedStructure
public import CappedRelativeLevelCoefficient

/-!
# Literal normalized native matrices inherit actual tensor structure

The true Jacobian entries are identified with the symmetric positive
normalized capped tensor. Their finite quadratic form is exactly its
Euclidean inner product. Actual weighted native coefficient classes
therefore have genuine a.e. symmetry and positivity. When p>=2, the true
gradient cap gives a common global upper norm bound before epsilon,L and
amplitude. No global parameter-independent lower eigenvalue is asserted.
Author: Codex AI; reuse the genuine Frechet/Jacobian
and finite-coordinate identities from pinned PDEAtlas and Mathlib.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set PDE.Analysis SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem normalized_capped_jacobian_symmetric {n : ℕ}
    (p μ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (a : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a i j =
      jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a j i := by
  have hd := hasFDerivAt_cappedScaleNormalizedFlux p μ ε L hε hL a
  rw [jacobianMatrix_apply_eq_fderiv hd.differentiableAt,hd.fderiv,
    jacobianMatrix_apply_eq_fderiv hd.differentiableAt,hd.fderiv]
  have hs := normalized_capped_tensor_symmetric p μ ε L a (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.inner_single_right,conj_trivial,mul_one,one_mul] using hs

theorem normalized_capped_jacobian_quadratic {n : ℕ}
    (p μ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (a : EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) :
    (∑ i : Fin n,∑ j : Fin n,jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a i j*ξ j*ξ i) =
      ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a) (WithLp.toLp 2 ξ),WithLp.toLp 2 ξ⟫_ℝ := by
  have hd := hasFDerivAt_cappedScaleNormalizedFlux p μ ε L hε hL a
  symm
  rw [← hd.fderiv,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul hd.differentiableAt (WithLp.toLp 2 ξ) i]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,PiLp.toLp_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem normalized_capped_native_symmetric_nonnegative {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p μ ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hγ : ∀ᵐ x ∂domainMeasure n V, 0 ≤ γ x)
    (A : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) (g x) i j) :
    (∀ᵐ x ∂domainMeasure n V, ∀ i j, A i j x=A j i x) ∧
    (∀ᵐ x ∂domainMeasure n V, ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) := by
  have hrep := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA i))
  constructor
  · filter_upwards [hrep] with x hx
    intro i j
    rw [hx i j,hx j i,normalized_capped_jacobian_symmetric p μ ε L hε hL (g x) i j]
  · filter_upwards [hrep,hγ] with x hx hγx
    intro ξ
    have ht := normalized_capped_tensor_nonnegative p μ ε L hp hε hL (g x) (WithLp.toLp 2 ξ)
    rw [← normalized_capped_jacobian_quadratic p μ ε L hε hL (g x) ξ] at ht
    have hmul := mul_nonneg hγx ht
    convert hmul using 1
    simp only [hx,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem normalized_capped_native_global_upper_of_two_le {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p μ ε L G : ℝ) (hp : 2 ≤ p) (hε : 0 < ε) (hL : 0 < L) (hG : 0 ≤ G)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hγ : ∀ᵐ x ∂domainMeasure n V, ‖γ x‖ ≤ G)
    (hg : ∀ᵐ x ∂domainMeasure n V, ‖g x‖ ≤ μ)
    (A : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => γ x*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) (g x) i j) :
    ∀ i j, ‖A i j‖ ≤ G*max 1 (p-1) := by
  intro i j
  apply Lp.norm_top_le_of_ae_bound (mul_nonneg hG (zero_le_one.trans (le_max_left _ _)))
  filter_upwards [hγ,hg,hA i j] with x hγx hgx hAx
  rw [hAx,norm_mul]
  apply mul_le_mul hγx ?_ (norm_nonneg _) hG
  have hd := hasFDerivAt_cappedScaleNormalizedFlux p μ ε L hε hL (g x)
  rw [jacobianMatrix_apply_eq_fderiv hd.differentiableAt,hd.fderiv]
  have hT := normalized_capped_tensor_global_upper_of_two_le p μ ε L hp hε hL (g x) hgx
  exact ((PiLp.norm_apply_le _ i).trans
    (((((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L (g x))).le_opNorm _)).trans
      (by simpa only [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one] using hT)


end WeightedCalderon.CriticalRegularity
