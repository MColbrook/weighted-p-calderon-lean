module

public import WeightedDivergenceExpansion

/-!
# Exact h remainder of the actual shifted divergence

The remainder coefficients are derived from actual derivatives of E and
from the actual logarithmic gradient factor.  The statement is an exact
operator identity, not an asymptotic or an assumed expansion.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def perturbedMatrixCoefficient (h : ℝ)
    (K E : Fin n → Fin n → Space n → ℝ) (i j : Fin n) : Space n → ℝ :=
  fun x => K i j x + h * E i j x

theorem perturbedMatrixCoefficient_contDiff (h : ℝ)
    (K E : Fin n → Fin n → Space n → ℝ)
    (hK : ∀ i j, ContDiff ℝ ∞ (K i j)) (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (i j : Fin n) :
    ContDiff ℝ ∞ (perturbedMatrixCoefficient h K E i j) :=
  (hK i j).add (contDiff_const.mul (hE i j))

def perturbedDriftCoefficient (h : ℝ)
    (l g : Fin n → Space n → ℝ) (i : Fin n) : Space n → ℝ :=
  fun x => l i x + h * g i x

theorem perturbedDriftCoefficient_contDiff (h : ℝ)
    (l g : Fin n → Space n → ℝ)
    (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (i : Fin n) :
    ContDiff ℝ ∞ (perturbedDriftCoefficient h l g i) :=
  (hl i).add (contDiff_const.mul (hg i))

def divergenceRemainderFirst (h : ℝ)
    (l g : Fin n → Space n → ℝ) (K E : Fin n → Fin n → Space n → ℝ) (i j : Fin n) :
    Space n → ℝ :=
  fun x => scaledCoefficientDerivative h i (E i j) x + l i x * E i j x +
    g i x * perturbedMatrixCoefficient h K E i j x

theorem divergenceRemainderFirst_contDiff (h : ℝ)
    (l g : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (K E : Fin n → Fin n → Space n → ℝ) (hK : ∀ i j, ContDiff ℝ ∞ (K i j))
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (i j : Fin n) :
    ContDiff ℝ ∞ (divergenceRemainderFirst h l g K E i j) :=
  ((scaledCoefficientDerivative_contDiff h i _ (hE i j)).add ((hl i).mul (hE i j))).add
    ((hg i).mul (perturbedMatrixCoefficient_contDiff h K E hK hE i j))

def divergenceRemainderZeroth (h : ℝ) (a : Fin n)
    (l g : Fin n → Space n → ℝ) (K E : Fin n → Fin n → Space n → ℝ) : Space n → ℝ :=
  fun x => ∑ i, divergenceRemainderFirst h l g K E i a x

def divergenceRemainderDrift (h : ℝ) (a : Fin n)
    (l g : Fin n → Space n → ℝ) (K E : Fin n → Fin n → Space n → ℝ) (j : Fin n) : Space n → ℝ :=
  fun x => (∑ i, divergenceRemainderFirst h l g K E i j x) + E j a x

theorem divergenceRemainderZeroth_contDiff (h : ℝ) (a : Fin n)
    (l g : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (K E : Fin n → Fin n → Space n → ℝ) (hK : ∀ i j, ContDiff ℝ ∞ (K i j))
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) :
    ContDiff ℝ ∞ (divergenceRemainderZeroth h a l g K E) :=
  ContDiff.sum (fun i hi => divergenceRemainderFirst_contDiff h l g hl hg K E hK hE i a)

theorem divergenceRemainderDrift_contDiff (h : ℝ) (a : Fin n)
    (l g : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (K E : Fin n → Fin n → Space n → ℝ) (hK : ∀ i j, ContDiff ℝ ∞ (K i j))
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (j : Fin n) :
    ContDiff ℝ ∞ (divergenceRemainderDrift h a l g K E j) :=
  (ContDiff.sum (fun i hi => divergenceRemainderFirst_contDiff h l g hl hg K E hK hE i j)).add (hE j a)

theorem scaledCoefficientDerivative_add_const_mul (h : ℝ) (i : Fin n)
    (f g : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) (x : Space n) :
    scaledCoefficientDerivative h i (fun y => f y + c * g y) x =
      scaledCoefficientDerivative h i f x + c * scaledCoefficientDerivative h i g x := by
  have hd := (hf.differentiable (by simp) x).hasFDerivAt.add
    ((hg.differentiable (by simp) x).hasFDerivAt.const_mul c)
  change HasFDerivAt (fun y => f y + c * g y) _ x at hd
  unfold scaledCoefficientDerivative
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem divergenceFirstCoefficient_perturbation (h : ℝ)
    (l g : Fin n → Space n → ℝ)
    (K E : Fin n → Fin n → Space n → ℝ) (hK : ∀ i j, ContDiff ℝ ∞ (K i j))
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (i j : Fin n) (x : Space n) :
    divergenceFirstCoefficient h (perturbedDriftCoefficient h l g)
        (perturbedMatrixCoefficient h K E) i j x =
      divergenceFirstCoefficient h l K i j x + h * divergenceRemainderFirst h l g K E i j x := by
  unfold divergenceFirstCoefficient divergenceRemainderFirst perturbedDriftCoefficient
  change scaledCoefficientDerivative h i (fun y => K i j y + h * E i j y) x +
    (l i x + h * g i x) * (K i j x + h * E i j x) = _
  rw [scaledCoefficientDerivative_add_const_mul h i _ _ (hK i j) (hE i j) h x]
  simp only [perturbedMatrixCoefficient]
  ring

theorem secondOrderTestOperator_add_scaled (h : ℝ)
    (b0 q0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0) (hq0 : ContDiff ℝ ∞ q0)
    (b1 q1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (hq1 : ∀ i, ContDiff ℝ ∞ (q1 i))
    (b2 q2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j))
    (hq2 : ∀ i j, ContDiff ℝ ∞ (q2 i j)) :
    secondOrderTestOperator (Ω := Ω) h (fun x => b0 x + h * q0 x) (hb0.add (contDiff_const.mul hq0))
      (fun i x => b1 i x + h * q1 i x) (fun i => (hb1 i).add (contDiff_const.mul (hq1 i)))
      (fun i j x => b2 i j x + h * q2 i j x) (fun i j => (hb2 i j).add (contDiff_const.mul (hq2 i j))) =
      secondOrderTestOperator h b0 hb0 b1 hb1 b2 hb2 +
        scaledSecondOrderTestOperator h q0 hq0 q1 hq1 q2 hq2 := by
  apply LinearMap.ext
  intro φ
  simp only [LinearMap.add_apply, secondOrderTestOperator_apply, scaledSecondOrderTestOperator_apply]
  ext x
  simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, multiplier_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_add]
  ring

theorem shiftedWeightedDivergenceTest_perturbation (h : ℝ) (a : Fin n)
    (l g : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (K E : Fin n → Fin n → Space n → ℝ) (hK : ∀ i j, ContDiff ℝ ∞ (K i j))
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) :
    shiftedWeightedDivergenceTest (Ω := Ω) h a
      (perturbedDriftCoefficient h l g) (perturbedDriftCoefficient_contDiff h l g hl hg)
      (perturbedMatrixCoefficient h K E) (perturbedMatrixCoefficient_contDiff h K E hK hE) =
      shiftedWeightedDivergenceTest h a l hl K hK +
        scaledSecondOrderTestOperator h
          (divergenceRemainderZeroth h a l g K E) (divergenceRemainderZeroth_contDiff h a l g hl hg K E hK hE)
          (divergenceRemainderDrift h a l g K E) (divergenceRemainderDrift_contDiff h a l g hl hg K E hK hE)
          E hE := by
  classical
  rw [shiftedWeightedDivergenceTest_collected, shiftedWeightedDivergenceTest_collected]
  have hz : divergenceZerothCoefficient h a (perturbedDriftCoefficient h l g) (perturbedMatrixCoefficient h K E) =
      fun x => divergenceZerothCoefficient h a l K x + h * divergenceRemainderZeroth h a l g K E x := by
    funext x
    simp only [divergenceZerothCoefficient, divergenceRemainderZeroth,
      divergenceFirstCoefficient_perturbation h l g K E hK hE,
      Finset.sum_add_distrib, Finset.mul_sum]
  have hfirst : divergenceDriftCoefficient h a (perturbedDriftCoefficient h l g) (perturbedMatrixCoefficient h K E) =
      fun j x => divergenceDriftCoefficient h a l K j x + h * divergenceRemainderDrift h a l g K E j x := by
    funext j x
    simp only [divergenceDriftCoefficient, divergenceRemainderDrift,
      divergenceFirstCoefficient_perturbation h l g K E hK hE,
      Finset.sum_add_distrib, mul_add, Finset.mul_sum, perturbedMatrixCoefficient]
    ring
  simp only [hz, hfirst]
  exact secondOrderTestOperator_add_scaled h _ _ _ _ _ _ _ _ _ _ _ _

end

end WeightedCalderon.CompactTest
