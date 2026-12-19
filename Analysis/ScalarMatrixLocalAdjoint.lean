module
public import ScalarMatrixGermLocality
public import SmoothCompactFunctionGerm
import Mathlib.Tactic

/-! Actual compact adjointness for locally smooth coefficients and states.
Global smooth germs are constructed on the true compact test support.
The transpose, integrability and all support reductions are explicit.
New AI proof Codex AI; attributed compact IBP and germ calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators Distributions
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem scalarMatrixNegativeDivergence_fun_germ
    (a : Fin n → Fin n → E → ℝ) (u v : E → ℝ) (x : E)
    (huv : u =ᶠ[𝓝 x] v) :
    scalarMatrixNegativeDivergence a u x =
      scalarMatrixNegativeDivergence a v x := by
  unfold scalarMatrixNegativeDivergence
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hgrad : PDE.partialDeriv j u =ᶠ[𝓝 x] PDE.partialDeriv j v := by
    filter_upwards [huv.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L => L (EuclideanSpace.single j 1)) hy
  congr 1
  exact PDE.partialDeriv_eq_of_fderiv_eq
    (((Filter.EventuallyEq.rfl : a i j =ᶠ[𝓝 x] a i j).mul hgrad).fderiv_eq (𝕜 := ℝ)) i

theorem local_scalarMatrixNegativeDivergence_compact_adjoint
    (S : Set E) (hS : IsOpen S)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiffOn ℝ ∞ (a i j) S)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u S)
    (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hSupp : tsupport phi ⊆ S) :
    Integrable (fun x => u x*scalarMatrixNegativeDivergence a phi x) ∧
    Integrable (fun x => phi x*scalarMatrixNegativeDivergence (fun i j => a j i) u x) ∧
    (∫ x,u x*scalarMatrixNegativeDivergence a phi x) =
      ∫ x,phi x*scalarMatrixNegativeDivergence (fun i j => a j i) u x := by
  have hGerm (i j : Fin n) := exists_global_compact_smooth_function_germ
    S (tsupport phi) hS hc hSupp (a i j) (ha i j)
  choose A hA using hGerm
  obtain ⟨v,hv⟩ := exists_global_compact_smooth_function_germ
    S (tsupport phi) hS hc hSupp u hu
  let b : Fin n → Fin n → E → ℝ := fun i j => (A i j : E → ℝ)
  have hb (i j : Fin n) : ContDiff ℝ ∞ (b i j) := (A i j).contDiff
  have hLeft : (fun x => u x*scalarMatrixNegativeDivergence a phi x) =
      fun x => v x*scalarMatrixNegativeDivergence b phi x := by
    funext x
    by_cases hx : x∈tsupport phi
    · rw [← (hv x hx).eq_of_nhds]
      exact congrArg (fun z : ℝ => v x*z)
        (scalarMatrixNegativeDivergence_coeff_germ a b phi x
          (fun i j => (hA i j x hx).symm))
    · simp only [scalarMatrixNegativeDivergence_zero_off_tsupport a phi x hx,
        scalarMatrixNegativeDivergence_zero_off_tsupport b phi x hx,mul_zero]
  have hRight : (fun x => phi x*
        scalarMatrixNegativeDivergence (fun i j => a j i) u x) =
      fun x => phi x*scalarMatrixNegativeDivergence (fun i j => b j i) v x := by
    funext x
    by_cases hx : x∈tsupport phi
    · apply congrArg (fun z : ℝ => phi x*z)
      exact (scalarMatrixNegativeDivergence_coeff_germ
        (fun i j => a j i) (fun i j => b j i) u x
        (fun i j => (hA j i x hx).symm)).trans
        (scalarMatrixNegativeDivergence_fun_germ (fun i j => b j i)
          u v x (hv x hx).symm)
    · simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  rw [hLeft,hRight]
  refine ⟨?_,?_,scalarMatrixNegativeDivergence_compact_adjoint
    b hb v phi v.contDiff hphi hc⟩
  · exact (v.contDiff.continuous.mul
      (contDiff_scalarMatrixNegativeDivergence b hb phi hphi).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_scalarMatrixNegativeDivergence b phi hc).mul_left)
  · exact (hphi.continuous.mul
      (contDiff_scalarMatrixNegativeDivergence (fun i j => b j i)
        (fun i j => hb j i) v v.contDiff).continuous).integrable_of_hasCompactSupport hc.mul_right

end WeightedCalderon.DistributionRegularity
