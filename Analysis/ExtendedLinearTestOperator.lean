module

public import FullLinearTestOperator
public import EllipticCutoffFamilies
public import C1ExponentialLinearFlux

/-! The global elliptic cutoff operator equals the actual full source operator on tests. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def extendedFullLinearTestOperator (a b : Fin n) (p h : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) : Module.End ℝ (SmoothTest Ω) :=
  secondOrderTestOperator h
    (extendedFullLinearCoefficient a b p E G χ h (.inl ()))
      (extendedFullLinearCoefficient_contDiff a b p E G hE hG χ hχ h _)
    (fun j => extendedFullLinearCoefficient a b p E G χ h (.inr (.inl j)))
      (fun j => extendedFullLinearCoefficient_contDiff a b p E G hE hG χ hχ h _)
    (fun i j => extendedFullLinearCoefficient a b p E G χ h (.inr (.inr (i,j))))
      (fun i j => extendedFullLinearCoefficient_contDiff a b p E G hE hG χ hχ h _)

set_option maxHeartbeats 1000000 in
theorem extendedFullLinearTestOperator_eq (a b : Fin n) (p h : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχone : ∀ x ∈ Ω, χ x = 1) :
    extendedFullLinearTestOperator (Ω := Ω) a b p h E G hE hG χ hχ =
      fullLinearTestOperator a b p h E G hE hG := by
  classical
  apply LinearMap.ext
  intro φ
  apply test_eq_of_eqOn_domain
  intro x hx
  simp only [extendedFullLinearTestOperator, fullLinearTestOperator, secondOrderTestOperator_apply,
    FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, multiplier_apply, smul_eq_mul]
  simp_rw [extendedFullLinearCoefficient_eq_of_cutoff_one a b p h E G χ _ x (hχone x hx)]


end WeightedCalderon.Profile
