module

public import WeightedDivergenceTest

/-! The exact collected second-order form of the actual shifted divergence. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def secondOrderTestOperator (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j)) :
    Module.End ℝ (SmoothTest Ω) :=
  multiplier b0 hb0 +
    (∑ i, (multiplier (b1 i) (hb1 i)).comp (h • coordinateTestDerivative i)) +
    ∑ i, ∑ j, (multiplier (b2 i j) (hb2 i j)).comp
      (h ^ 2 • (coordinateTestDerivative i).comp (coordinateTestDerivative j))

def divergenceZerothCoefficient (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (A : Fin n → Fin n → Space n → ℝ) : Space n → ℝ :=
  fun x => ∑ i, divergenceFirstCoefficient h l A i a x

def divergenceDriftCoefficient (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (A : Fin n → Fin n → Space n → ℝ) (j : Fin n) : Space n → ℝ :=
  fun x => (∑ i, divergenceFirstCoefficient h l A i j x) + A j a x

theorem divergenceZerothCoefficient_contDiff (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) :
    ContDiff ℝ ∞ (divergenceZerothCoefficient h a l A) := by
  exact ContDiff.sum (fun i hi => divergenceFirstCoefficient_contDiff h l hl A hA i a)

theorem divergenceDriftCoefficient_contDiff (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (j : Fin n) :
    ContDiff ℝ ∞ (divergenceDriftCoefficient h a l A j) := by
  exact (ContDiff.sum (fun i hi => divergenceFirstCoefficient_contDiff h l hl A hA i j)).add (hA j a)

theorem secondOrderTestOperator_apply (h : ℝ)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j)) (φ : SmoothTest Ω) :
    secondOrderTestOperator h b0 hb0 b1 hb1 b2 hb2 φ =
      multiplier b0 hb0 φ + (∑ i, multiplier (b1 i) (hb1 i) (h • coordinateTestDerivative i φ)) +
      ∑ i, ∑ j, multiplier (b2 i j) (hb2 i j)
        (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ)) := by
  simp only [secondOrderTestOperator, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.smul_apply]

theorem shiftedWeightedDivergenceTest_collected (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) :
    shiftedWeightedDivergenceTest (Ω := Ω) h a l hl A hA =
      secondOrderTestOperator h
        (divergenceZerothCoefficient h a l A) (divergenceZerothCoefficient_contDiff h a l hl A hA)
        (divergenceDriftCoefficient h a l A) (divergenceDriftCoefficient_contDiff h a l hl A hA) A hA := by
  classical
  apply LinearMap.ext
  intro φ
  rw [shiftedWeightedDivergenceTest_expand, secondOrderTestOperator_apply]
  ext x
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul, Finset.sum_apply,
    Pi.add_apply, Pi.smul_apply, multiplier_apply, smul_eq_mul,
    divergenceZerothCoefficient, divergenceDriftCoefficient]
  simp only [Finset.sum_add_distrib, Finset.sum_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun i j => divergenceFirstCoefficient h l A i j x *
    (h * coordinateTestDerivative j φ x))]
  ring

end

end WeightedCalderon.CompactTest
