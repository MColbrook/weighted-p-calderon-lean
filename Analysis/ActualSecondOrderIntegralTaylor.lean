module
public import Mathlib.Analysis.Calculus.TaylorIntegral
/-! Literal second-order integral Taylor remainder in arbitrary real
normed domain and Banach codomain. This is the actual (1-t) integral
used for the manuscript's D136 coefficients, not an alternative analytic
factorization. Reuses Moritz Doll's pinned Mathlib multivariable integral
Taylor theorem (Apache-2.0). Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_second_order_integral_taylor
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E→F) (x z : E)
    (hf : ∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 2 f (x+t • z)) :
    f (x+z)-f x-fderiv ℝ f x z=
      ∫ t in (0:ℝ)..1,(1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z) z z := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := x) (y := z) (n := 1) hf
  have hSimple : f (x+z)=f x+fderiv ℝ f x z+
      ∫ t in (0:ℝ)..1,(1-t) •
        iteratedFDeriv ℝ (1+1) f (x+t • z) (fun _ => z) := by
    simpa only [Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton,
      Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,
      iteratedFDeriv_zero_apply,iteratedFDeriv_one_apply,pow_one] using! h
  have hIntegrand :
      (fun t : ℝ => (1-t) • iteratedFDeriv ℝ (1+1) f (x+t • z)
        (fun _ : Fin (1+1) => z))=
      (fun t : ℝ => (1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z) z z) := by
    funext t
    exact congrArg (fun v : F => (1-t) • v)
      (iteratedFDeriv_two_apply f (x+t • z) (fun _ => z))
  have hFormula : f (x+z)=f x+fderiv ℝ f x z+
      ∫ t in (0:ℝ)..1,(1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z) z z := by
    simpa only [hIntegrand] using! hSimple
  rw [hFormula]
  abel

end WeightedCalderon
end
