module

public import C1NormalizedLinearFlux
public import NormalizedScalarOperator

/-!
# The actual exponential normalization and C¹ formal-adjoint flux bridge

For q=κexp(b), the quotient drift is exactly the logarithmic drift already
used in the literal source operator. A true forward identity on the test
domain identifies its compact-test adjoint, then gives the normalized flux
pairing for every C¹ unknown.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem test_eq_of_eqOn_domain (φ ψ : SmoothTest Ω)
    (h : EqOn (φ : Space n → ℝ) (ψ : Space n → ℝ) (Ω : Set (Space n))) : φ = ψ := by
  ext x
  by_cases hx : x ∈ Ω
  · exact h hx
  · have hφ : x ∉ tsupport (φ : Space n → ℝ) := fun hs => hx (φ.tsupport_subset hs)
    have hψ : x ∉ tsupport (ψ : Space n → ℝ) := fun hs => hx (ψ.tsupport_subset hs)
    rw [image_eq_zero_of_notMem_tsupport hφ, image_eq_zero_of_notMem_tsupport hψ]

theorem normalizedWeakDrift_exponential_eq (κ p h : ℝ) (hκ : κ ≠ 0)
    (a i : Fin n) (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (x : Space n) :
    normalizedWeakDrift p h a (fun y => κ * Real.exp (b y)) i x =
      logarithmicLeftDrift p h a b i x := by
  have hd := ((hb.differentiable (by simp) x).hasFDerivAt.exp).const_mul κ
  have hD : coordinateDerivative i (fun y => κ * Real.exp (b y)) x =
      κ * Real.exp (b x) * coordinateDerivative i b x := by
    unfold coordinateDerivative
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  unfold normalizedWeakDrift logarithmicLeftDrift modelLeftDrift
  rw [hD]
  field_simp [hκ, Real.exp_ne_zero (b x)]
  <;> ring

theorem normalizedExponentialMatrixFluxTest_eq_any_adjoint (κ p h : ℝ) (hκ : κ ≠ 0)
    (a : Fin n) (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (T Pstar : Module.End ℝ (SmoothTest Ω))
    (hT : ∀ ξ : SmoothTest Ω, ∀ x ∈ Ω,
      normalizedSourceScalarOperator κ p h a b (fun i j x => κ * Real.exp (b x) * A i j x)
        (ξ : Space n → ℝ) x = T ξ x)
    (hPstar : ∀ ξ φ : SmoothTest Ω, pairing (T ξ) φ = pairing ξ (Pstar φ))
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (φ : SmoothTest Ω) :
    (∫ x : Space n, normalizedMatrixFluxTestIntegrand p h a
      (fun y => κ * Real.exp (b y)) A g φ x) = functionPairing g (Pstar φ) := by
  let q : Space n → ℝ := fun y => κ * Real.exp (b y)
  have hconst : ContDiff ℝ ∞ (fun _ : Space n => κ) := contDiff_const
  have hq : ContDiff ℝ ∞ q := hconst.mul hb.exp
  have hqn : ∀ x, q x ≠ 0 := fun x => mul_ne_zero hκ (Real.exp_ne_zero _)
  let l := normalizedWeakDrift p h a q
  let hl := normalizedWeakDrift_contDiff p h a q hq hqn
  let DOP : Module.End ℝ (SmoothTest Ω) := shiftedWeightedDivergenceTest h a l hl A hA
  have hDOP (ξ : SmoothTest Ω) (x : Space n) :
      DOP ξ x = normalizedSourceScalarOperator κ p h a b
        (fun i j y => κ * Real.exp (b y) * A i j y) (ξ : Space n → ℝ) x := by
    rw [normalizedSourceScalarOperator_weighted κ p h hκ a b hb A hA (ξ : Space n → ℝ) ξ.contDiff x,
      exponentialWeightedScalarDivergence_eq p h a b hb A hA (ξ : Space n → ℝ) ξ.contDiff x]
    change shiftedWeightedDivergenceTest h a l hl A hA ξ x = _
    rw [shiftedWeightedDivergenceTest_apply_scalar]
    have hleq : l = logarithmicLeftDrift p h a b := by
      funext i y
      exact normalizedWeakDrift_exponential_eq κ p h hκ a i b hb y
    rw [hleq]
  have hDT : DOP = T := by
    apply LinearMap.ext
    intro ξ
    apply test_eq_of_eqOn_domain
    intro x hx
    exact (hDOP ξ x).trans (hT ξ x hx)
  have hDPstar : ∀ ξ ψ : SmoothTest Ω, pairing (DOP ξ) ψ = pairing ξ (Pstar ψ) := by
    intro ξ ψ
    rw [hDT]
    exact hPstar ξ ψ
  exact normalizedMatrixFluxTest_eq_any_formalAdjoint p h a q hq hqn A hA Pstar hDPstar g hg φ

end WeightedCalderon.CompactTest
