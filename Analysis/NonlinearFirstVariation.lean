module

public import ParameterDivergenceDerivative
public import ActualTransformedLinearOperator

/-!
# Actual first variation of the nonlinear transformed differential expression

The derivative is a genuine HasDerivAt statement along every smooth
amplitude direction. It is proved by the real flux chain rule and the
actual mixed-derivative/divergence theorem, with local noncriticality.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem relativeGradient_contDiff (h : ℝ) (a : Fin (n + 2))
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (relativeGradient a h f) := by
  have he : ContDiff ℝ ∞ (fun _ : Space (n + 2) => EuclideanSpace.basisFun (Fin (n + 2)) ℝ a) := contDiff_const
  have hc : ContDiff ℝ ∞ (fun _ : Space (n + 2) => h) := contDiff_const
  simpa only [relativeGradient, Pi.add_def, Pi.smul_def] using!
    (hf.smul he).add (hc.smul (gradient_contDiff f hf))

theorem relativeGradient_add_const_mul (h : ℝ) (a : Fin (n + 2))
    (f g : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (t : ℝ) (x : Space (n + 2)) :
    relativeGradient a h (fun y => f y + t * g y) x =
      relativeGradient a h f x + t • relativeGradient a h g x := by
  unfold relativeGradient
  rw [gradient_add_const_mul f g t x (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [add_smul, mul_smul, smul_add]
  module

theorem parameterizedTransformedFlux_contDiffAt (p : ℝ)
    (γ j : Space (n + 2) → ℝ) (hγ : ContDiff ℝ ∞ γ) (hj : ContDiff ℝ ∞ j)
    (A : Space (n + 2) → Space (n + 2) →L[ℝ] Space (n + 2)) (hA : ContDiff ℝ ∞ A)
    (Z : Space (n + 2) × ℝ → Space (n + 2)) (hZ : ContDiff ℝ ∞ Z)
    (z : Space (n + 2) × ℝ) (hjne : j z.1 ≠ 0) (hne : (A z.1).adjoint (Z z) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : Space (n + 2) × ℝ => transformedFlux p (γ w.1) (j w.1) (A w.1) (Z w)) z := by
  have hAp : ContDiff ℝ ∞ (fun w : Space (n + 2) × ℝ => A w.1) := hA.comp contDiff_fst
  have hAdj : ContDiff ℝ ∞ (fun w : Space (n + 2) × ℝ => (A w.1).adjoint) := by
    convert! (endomorphismAdjointRealCLM n).contDiff.comp hAp using 1
  have harg : ContDiff ℝ ∞ (fun w => (A w.1).adjoint (Z w)) := hAdj.clm_apply hZ
  have hflux : ContDiffAt ℝ ∞ (fun w => flux p 1 ((A w.1).adjoint (Z w))) z := by
    convert! (contDiffAt_flux p 1 ((A z.1).adjoint (Z z)) hne).comp z harg.contDiffAt using 1
  have hscalar : ContDiffAt ℝ ∞ (fun w : Space (n + 2) × ℝ => γ w.1 / j w.1) z :=
    (hγ.comp contDiff_fst).contDiffAt.div (hj.comp contDiff_fst).contDiffAt hjne
  convert! hscalar.smul (hAp.contDiffAt.clm_apply hflux) using 1

def transformedNonlinearScalar (κ p h : ℝ) (a : Fin (n + 2))
    (γ j : Space (n + 2) → ℝ) (A : Space (n + 2) → Space (n + 2) →L[ℝ] Space (n + 2))
    (f : Space (n + 2) → ℝ) (x : Space (n + 2)) : ℝ :=
  (κ * γ x)⁻¹ * (h * euclideanDivergence (fun y =>
    transformedFlux p (γ y) (j y) (A y) (relativeGradient a h f y)) x +
    (p - 1) * transformedFlux p (γ x) (j x) (A x) (relativeGradient a h f x) a)

def transformedLinearFluxField (p h : ℝ) (a : Fin (n + 2))
    (γ j : Space (n + 2) → ℝ) (A : Space (n + 2) → Space (n + 2) →L[ℝ] Space (n + 2))
    (f g : Space (n + 2) → ℝ) (x : Space (n + 2)) : Space (n + 2) :=
  fderiv ℝ (transformedFlux p (γ x) (j x) (A x)) (relativeGradient a h f x) (relativeGradient a h g x)

theorem hasDerivAt_transformedFlux_amplitude_variation (p h : ℝ) (a : Fin (n + 2))
    (γ j : Space (n + 2) → ℝ) (A : Space (n + 2) → Space (n + 2) →L[ℝ] Space (n + 2))
    (f g : Space (n + 2) → ℝ) (x : Space (n + 2))
    (hne : (A x).adjoint (relativeGradient a h f x) ≠ 0) :
    HasDerivAt (fun t : ℝ => transformedFlux p (γ x) (j x) (A x)
      (relativeGradient a h f x + t • relativeGradient a h g x))
      (transformedLinearFluxField p h a γ j A f g x) 0 := by
  have harg : HasDerivAt (fun t : ℝ => relativeGradient a h f x + t • relativeGradient a h g x)
      (relativeGradient a h g x) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (relativeGradient a h f x)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (relativeGradient a h g x)) using 1
    <;> simp
  have hb : HasFDerivAt (transformedFlux p (γ x) (j x) (A x))
      (transformedFluxDerivative p (γ x) (j x) (A x) (relativeGradient a h f x))
      (relativeGradient a h f x + (0 : ℝ) • relativeGradient a h g x) := by
    simpa only [zero_smul, add_zero] using!
      transformedFlux_hasFDerivAt p (γ x) (j x) (A x) (relativeGradient a h f x) hne
  have hd := hb.comp_hasDerivAt 0 harg
  simpa only [Function.comp_def, transformedLinearFluxField, transformedFlux_fderiv p (γ x) (j x) (A x) _ hne] using! hd

theorem hasDerivAt_transformedNonlinearScalar_variation (κ p h : ℝ) (a : Fin (n + 2))
    (γ j : Space (n + 2) → ℝ) (hγ : ContDiff ℝ ∞ γ) (hj : ContDiff ℝ ∞ j)
    (A : Space (n + 2) → Space (n + 2) →L[ℝ] Space (n + 2)) (hA : ContDiff ℝ ∞ A)
    (f g : Space (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space (n + 2)) (hjne : j x ≠ 0) (hne : (A x).adjoint (relativeGradient a h f x) ≠ 0) :
    HasDerivAt (fun t => transformedNonlinearScalar κ p h a γ j A (fun y => f y + t * g y) x)
      ((κ * γ x)⁻¹ * (h * euclideanDivergence (transformedLinearFluxField p h a γ j A f g) x +
        (p - 1) * transformedLinearFluxField p h a γ j A f g x a)) 0 := by
  let Z : Space (n + 2) × ℝ → Space (n + 2) :=
    fun z => relativeGradient a h f z.1 + z.2 • relativeGradient a h g z.1
  have hZ : ContDiff ℝ ∞ Z :=
    ((relativeGradient_contDiff h a f hf).comp contDiff_fst).add
      (contDiff_snd.smul ((relativeGradient_contDiff h a g hg).comp contDiff_fst))
  let F : Space (n + 2) × ℝ → Space (n + 2) :=
    fun z => transformedFlux p (γ z.1) (j z.1) (A z.1) (Z z)
  have hF : ContDiffAt ℝ ∞ F (x, 0) := by
    apply parameterizedTransformedFlux_contDiffAt p γ j hγ hj A hA Z hZ (x, 0) hjne
    simpa only [Z, zero_smul, add_zero] using hne
  have hdiv := hasDerivAt_euclideanDivergence_parameter F x 0 (hF.of_le (by simp))
  have hAdj : ContDiff ℝ ∞ (fun y => (A y).adjoint) := by
    convert! (endomorphismAdjointRealCLM n).contDiff.comp hA using 1
  have harg : ContDiff ℝ ∞ (fun y => (A y).adjoint (relativeGradient a h f y)) :=
    hAdj.clm_apply (relativeGradient_contDiff h a f hf)
  have heq : (fun y => deriv (fun t => F (y, t)) 0) =ᶠ[nhds x]
      transformedLinearFluxField p h a γ j A f g := by
    have hopen : IsOpen {y | (A y).adjoint (relativeGradient a h f y) ≠ 0} :=
      isOpen_ne.preimage harg.continuous
    filter_upwards [hopen.mem_nhds hne] with y hy
    exact (hasDerivAt_transformedFlux_amplitude_variation p h a γ j A f g y hy).deriv
  rw [euclideanDivergence_eq_of_eventuallyEq _ _ x heq] at hdiv
  have htime := hasDerivAt_transformedFlux_amplitude_variation p h a γ j A f g x hne
  have hcomp := (waveCoordinate a).hasFDerivAt.comp_hasDerivAt 0 htime
  have hcomp' : HasDerivAt (fun t => F (x, t) a) (transformedLinearFluxField p h a γ j A f g x a) 0 := by
    simpa only [Function.comp_def, waveCoordinate_apply, F, Z] using! hcomp
  have hmain := ((hdiv.const_mul h).add (hcomp'.const_mul (p - 1))).const_mul ((κ * γ x)⁻¹)
  convert! hmain using 1
  funext t
  unfold transformedNonlinearScalar
  simp_rw [relativeGradient_add_const_mul h a f g hf hg t]
  rfl

end

end WeightedCalderon.Profile
