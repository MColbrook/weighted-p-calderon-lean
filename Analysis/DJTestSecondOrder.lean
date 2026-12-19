module

public import UniformTestForcing
public import Proof.CalderonPatch.GreenPoleScaledJet

/-! Actual scalar second-order expansion and a derived compact-region
bound for the genuine DJ test forcing. The bound is derived from actual
smooth coefficient values/derivatives and true first/second test jets.
The finite-sum estimate adapts the already attributed OpenAICalderon
GreenPoleScaledJet.exists_laplace_bound_of_uniform_jets to the literal
Euclidean divergence-form tensor, without passing through a metric or
imposing dimension at least three. OpenAICalderon commit
606ebcb3305a1780744151f8455e6ab81243e8fc, Cârstea/Oksanen, BSD-3-Clause;
all Mathlib and PDEAtlas attribution in imports is retained.
New bridge: Codex AI. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set Matrix SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff Distributions Gradient

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The literal unshifted divergence-form second-order expression. -/
def matrixNegativeDivergence (A : Fin n → Fin n → Space n → ℝ)
    (f : Space n → ℝ) (x : Space n) : ℝ :=
  -∑ i : Fin n, CalderonN.coordDeriv i
    (fun y ↦ ∑ j : Fin n, A i j y * CalderonN.coordDeriv j f y) x

 theorem matrixNegativeDivergence_eq_expansion
    (U : Set (Space n)) (hU : IsOpen U)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space n) (hx : x ∈ U) :
    matrixNegativeDivergence A f x =
      -∑ i : Fin n, ∑ j : Fin n,
        (CalderonN.coordDeriv i (A i j) x * CalderonN.coordDeriv j f x +
          A i j x * CalderonN.hessian f x i j) := by
  have hAd (i j : Fin n) : DifferentiableAt ℝ (A i j) x :=
    ((hA i j).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hfc (j : Fin n) : ContDiff ℝ ∞ (CalderonN.coordDeriv j f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hfd (j : Fin n) : DifferentiableAt ℝ (CalderonN.coordDeriv j f) x :=
    (hfc j).differentiable (by simp) x
  unfold matrixNegativeDivergence
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (fun y ↦ ∑ j : Fin n, A i j y * CalderonN.coordDeriv j f y) x)
    (CalderonN.axis i) = _
  have hsum : fderiv ℝ (fun y ↦ ∑ j : Fin n, A i j y * CalderonN.coordDeriv j f y) x =
      ∑ j : Fin n, fderiv ℝ (fun y ↦ A i j y * CalderonN.coordDeriv j f y) x :=
    fderiv_fun_sum (A := fun j y ↦ A i j y * CalderonN.coordDeriv j f y)
      (u := Finset.univ) (fun j _ ↦ (hAd i j).mul (hfd j))
  rw [hsum]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hm := congrArg (fun L : Space n →L[ℝ] ℝ ↦ L (CalderonN.axis i))
    ((hAd i j).hasFDerivAt.mul (hfd j).hasFDerivAt).fderiv
  have heq : A i j * CalderonN.coordDeriv j f =
      (fun y ↦ A i j y * CalderonN.coordDeriv j f y) := rfl
  rw [heq] at hm
  simpa only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    CalderonN.coordDeriv,CalderonN.hessian,mul_comm,add_comm] using hm

 theorem matrixNegativeDivergence_of_negative_identity_jet
    (U : Set (Space n)) (hU : IsOpen U)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (q : Space n) (hq : q ∈ U)
    (hfirst : ∀ j, CalderonN.coordDeriv j f q = 0)
    (hsecond : CalderonN.hessian f q = -(1 : CalderonN.Mat n)) :
    matrixNegativeDivergence A f q = ∑ i : Fin n, A i i q := by
  rw [matrixNegativeDivergence_eq_expansion U hU A hA f hf q hq]
  simp only [hfirst,mul_zero,zero_add,hsecond,Matrix.neg_apply,Matrix.one_apply,mul_neg,
    Finset.sum_neg_distrib,neg_neg,mul_ite,mul_one,mul_zero]
  simp

 theorem exists_matrixNegativeDivergence_bound_of_uniform_jets
    (U K : Set (Space n)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f →
      (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      ∀ x ∈ K, |matrixNegativeDivergence A f x| ≤ C := by
  let w (x : Space n) := ∑ i : Fin n, ∑ j : Fin n,
    (|CalderonN.coordDeriv i (A i j) x| + |A i j x|)
  have hdA (i j : Fin n) : ContDiffOn ℝ ∞ (CalderonN.coordDeriv i (A i j)) U :=
    ((hA i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hW : ContinuousOn w U := continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun j _ ↦
      (hdA i j).continuousOn.abs.add (hA i j).continuousOn.abs
  obtain ⟨C0,hC0⟩ := hK.exists_bound_of_continuousOn (hW.mono hKU)
  refine ⟨max C0 0 * B,by positivity,?_⟩
  intro f hf hb x hx
  have hd (j : Fin n) : |CalderonN.coordDeriv j f x| ≤ B := by
    have hh := (CalderonN.norm_iteratedFDeriv_coordDeriv_le hf.contDiffAt j 0).trans (hb 1 (by decide) x)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh
  have hH (i j : Fin n) : |CalderonN.hessian f x i j| ≤ B := by
    have hh := (CalderonN.norm_iteratedFDeriv_hessian_entry_le hf.contDiffAt i j 0).trans (hb 2 (by decide) x)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh
  rw [matrixNegativeDivergence_eq_expansion U hU A hA f hf x (hKU hx),abs_neg]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        (|CalderonN.coordDeriv i (A i j) x| * B + |A i j x| * B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd j) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hH i j) (abs_nonneg _))
    _ = w x * B := by simp only [w,Finset.sum_mul,add_mul]
    _ ≤ _ := by
      have hh : |w x| ≤ C0 := by simpa only [Real.norm_eq_abs] using hC0 x hx
      exact mul_le_mul_of_nonneg_right ((le_abs_self (w x)).trans (hh.trans (le_max_left _ _))) hB

 theorem uniformTestForcing_eq_matrixNegativeDivergence
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0) (φ : TestFunctionOn n Ω) :
    (uniformTestForcing Ω hΩ p γ a hγ ha hne φ : Space n → ℝ) =
      matrixNegativeDivergence (LinearizedLocal.coefficient p γ a) φ.1.toFun := by
  have hrow (i : Fin n) : (fun y ↦ uniformTestFlux p γ a φ y i) =
      fun y ↦ ∑ j : Fin n, LinearizedLocal.coefficient p γ a i j y *
        CalderonN.coordDeriv j φ.1.toFun y := by
    funext y
    unfold uniformTestFlux
    rw [NonlinearRegularity.clm_apply_eq_matrix_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [PDE.gradient_apply_eq_partialDeriv]
    rfl
  funext x
  rw [uniformTestForcing_apply]
  simp_rw [hrow]
  rfl

end WeightedCalderon.GreenSource
