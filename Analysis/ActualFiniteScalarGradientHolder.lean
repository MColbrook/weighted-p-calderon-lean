module
public import ActualRelativeScalarHolderSuccessor
public import BoundedHolderOperations

/-! Genuine actual finite gradient regularity/top Holder from a REAL scalar
C(k+1),alpha field. No Hessian or higher gradient reading is assumed. The
actual scalar-successor tensor identity and Riesz/curry RIGHT isometry
preserve the EXACT same top Holder constant/exponent. Codex AI
Codex AI; attributed Native actual scalar-jet identity,
Mathlib genuine gradient/fderiv calculus and linear isometries reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_finite_scalar_gradient_holder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (K : Set E) (θ : E → ℝ) (hθ : ContDiff ℝ (k+1) θ)
    (C a : NNReal) (hTop : HolderOnWith C a (iteratedFDeriv ℝ (k+1) θ) K) :
    ContDiff ℝ k (gradient θ) ∧
      HolderOnWith C a (iteratedFDeriv ℝ k (gradient θ)) K := by
  have hGrad : ContDiff ℝ k (gradient θ) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hθ.fderiv_right (m := k) (by simp))
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hJet (x : E) : iteratedFDeriv ℝ (k+1) θ x=
      actualScalarGradientTensorSuccessor k (iteratedFDeriv ℝ k (gradient θ) x) := by
    simpa only [iteratedFDerivWithin_univ] using
      actual_relative_scalar_successor_within_jet univ uniqueDiffOn_univ k θ hθ1
        (gradient θ) hGrad (fun _ _ => rfl) x (mem_univ x)
  refine ⟨hGrad,?_⟩
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hDist : dist (iteratedFDeriv ℝ k (gradient θ) x)
      (iteratedFDeriv ℝ k (gradient θ) y)=
      dist (iteratedFDeriv ℝ (k+1) θ x) (iteratedFDeriv ℝ (k+1) θ y) := by
    rw [hJet x,hJet y]
    exact (actualScalarGradientTensorSuccessor_dist k _ _).symm
  have hxy : dist (iteratedFDeriv ℝ k (gradient θ) x)
      (iteratedFDeriv ℝ k (gradient θ) y)≤(C : ℝ)*dist x y^(a : ℝ) := by
    rw [hDist]
    exact hTop.dist_le hx hy
  simpa only [dist_eq_norm] using hxy

end WeightedCalderon.CriticalRegularity
