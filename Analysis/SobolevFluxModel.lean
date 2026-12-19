module

public import RelativeFluxSobolevEstimate
public import PDE.Spaces.Sobolev.Calculus.Product.Algebra
public import PDE.Spaces.Sobolev.Calculus.Product.WholeSpaceMultiplier

/-!
# Actual Sobolev operators for the relative-flux formula

All products use the attributed PDEAtlas Sobolev multiplication maps.
A single operator budget is derived from a common W^{k,infinity}
coefficient bound, uniformly over all coefficients satisfying it.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k m : ℕ} [NeZero n]

abbrev WholeTop (n k : ℕ) := W^{k,∞}(ℝ^n)

def sobolevVectorSquare (hk : (n : ℝ) < 2 * (k : ℝ)) :
    (Fin m → WholeHk n k) →L[ℝ] (Fin m → WholeHk n k) →L[ℝ] WholeHk n k :=
  ∑ i : Fin m, (multiplication hk).bilinearComp
    (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj i)

def sobolevVectorCross (q : Fin m → WholeTop n k) :
    (Fin m → WholeHk n k) →L[ℝ] WholeHk n k :=
  ∑ i : Fin m, (wkMultiplication k (q i)).comp (ContinuousLinearMap.proj i)

theorem sobolevVectorSquare_apply (hk : (n : ℝ) < 2 * (k : ℝ))
    (U V : Fin m → WholeHk n k) :
    sobolevVectorSquare hk U V = ∑ i : Fin m, multiplication hk (U i) (V i) := by
  simp [sobolevVectorSquare]

theorem sobolevVectorCross_apply (q : Fin m → WholeTop n k)
    (U : Fin m → WholeHk n k) :
    sobolevVectorCross q U = ∑ i : Fin m, wkMultiplication k (q i) (U i) := by
  simp [sobolevVectorCross]

def sobolevSquareIncrement (hk : (n : ℝ) < 2 * (k : ℝ))
    (q : Fin m → WholeTop n k) (g : WholeTop n k) (U : Fin m → WholeHk n k) :
    WholeHk n k :=
  quadraticIncrement (sobolevVectorSquare hk) (sobolevVectorCross q)
    (wkMultiplication k g) U

def sobolevFluxRemainderComponent (hk : (n : ℝ) < 2 * (k : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (r : ℝ)
    (q : Fin m → WholeTop n k) (g a : WholeTop n k)
    (U : Fin m → WholeHk n k) (i : Fin m) : WholeHk n k :=
  relativeFluxRemainderModel (scalarSobolevReaction hk f hf hf0) r
    (sobolevVectorSquare hk) (sobolevVectorCross q) (wkMultiplication k g)
      (wkMultiplication k a) (wkMultiplication k (q i)) (ContinuousLinearMap.proj i)
        (multiplication hk) U

theorem norm_wkMultiplication_coefficient_le (D : ℝ) (hD : 0 ≤ D)
    (a : WholeTop n k) (ha : ‖a‖ ≤ D) :
    ‖wkMultiplication k a‖ ≤ wkTopMultiplierNormBound n k * D := by
  have hc := wkTopMultiplierNormBound_nonneg n k
  apply (wkMultiplication k a).opNorm_le_bound (mul_nonneg hc hD)
  intro U
  exact (norm_mul_wk_le k a U).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hc) (norm_nonneg U))

theorem norm_sobolevVectorCross_le (q : Fin m → WholeTop n k)
    (C : ℝ) (hC : 0 ≤ C) (hq : ∀ i, ‖wkMultiplication k (q i)‖ ≤ C) :
    ‖sobolevVectorCross q‖ ≤ (m : ℝ) * C := by
  apply (sobolevVectorCross q).opNorm_le_bound (mul_nonneg (Nat.cast_nonneg m) hC)
  intro U
  rw [sobolevVectorCross_apply]
  calc
    ‖∑ i : Fin m, wkMultiplication k (q i) (U i)‖ ≤
        ∑ i : Fin m, ‖wkMultiplication k (q i) (U i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, C * ‖U‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact ((wkMultiplication k (q i)).le_of_opNorm_le (hq i) (U i)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm U i) hC)
    _ = _ := by simp [mul_assoc]


local instance scalarEndNormedAddCommGroup :
    NormedAddCommGroup (WholeHk n k →L[ℝ] WholeHk n k) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance scalarEndNormedSpace :
    NormedSpace ℝ (WholeHk n k →L[ℝ] WholeHk n k) :=
  ContinuousLinearMap.toNormedSpace

local instance vectorRowNormedAddCommGroup :
    NormedAddCommGroup ((Fin m → WholeHk n k) →L[ℝ] WholeHk n k) := by
  convert! (ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Fin m → WholeHk n k)
    (F := WholeHk n k) (σ₁₂ := RingHom.id ℝ))

local instance vectorRowNormedSpace :
    NormedSpace ℝ ((Fin m → WholeHk n k) →L[ℝ] WholeHk n k) :=
  ContinuousLinearMap.toNormedSpace


local instance vectorBilinearNormedAddCommGroup :
    NormedAddCommGroup ((Fin m → WholeHk n k) →L[ℝ]
      (Fin m → WholeHk n k) →L[ℝ] WholeHk n k) := by
  convert! (ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Fin m → WholeHk n k)
    (F := (Fin m → WholeHk n k) →L[ℝ] WholeHk n k) (σ₁₂ := RingHom.id ℝ))
  all_goals try exact vectorRowNormedSpace
  all_goals rfl

theorem exists_uniform_sobolevFlux_operator_budget
    (hk : (n : ℝ) < 2 * (k : ℝ)) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧
      ‖sobolevVectorSquare (m := m) hk‖ ≤ B ∧ ‖multiplication hk‖ ≤ B ∧
      ∀ (q : Fin m → WholeTop n k) (g a : WholeTop n k),
        (∀ i, ‖q i‖ ≤ D) → ‖g‖ ≤ D → ‖a‖ ≤ D →
        ‖sobolevVectorCross q‖ ≤ B ∧ ‖wkMultiplication k g‖ ≤ B ∧
          ‖wkMultiplication k a‖ ≤ B ∧ ∀ i : Fin m,
            ‖wkMultiplication k (q i)‖ ≤ B ∧
              ‖(ContinuousLinearMap.proj i :
                (Fin m → WholeHk n k) →L[ℝ] WholeHk n k)‖ ≤ B := by
  let S := sobolevVectorSquare (n := n) (k := k) (m := m) hk
  let M := multiplication hk
  let C := wkTopMultiplierNormBound n k * D
  have hC : 0 ≤ C := mul_nonneg (wkTopMultiplierNormBound_nonneg n k) hD
  let B := 1 + ‖S‖ + ‖M‖ + ((m : ℝ) + 3) * C
  have hBC : C ≤ B := by
    dsimp [B]
    nlinarith [norm_nonneg S, norm_nonneg M, mul_nonneg (Nat.cast_nonneg m) hC]
  have hBmC : (m : ℝ) * C ≤ B := by
    dsimp [B]
    nlinarith [norm_nonneg S, norm_nonneg M]
  have hB1 : 1 ≤ B := by
    dsimp [B]
    nlinarith [norm_nonneg S, norm_nonneg M, mul_nonneg (Nat.cast_nonneg m) hC]
  have hBS : ‖S‖ ≤ B := by
    dsimp [B]
    nlinarith [norm_nonneg M, mul_nonneg (Nat.cast_nonneg m) hC]
  have hBM : ‖M‖ ≤ B := by
    dsimp [B]
    nlinarith [norm_nonneg S, mul_nonneg (Nat.cast_nonneg m) hC]
  refine ⟨B, hB1, hBS, hBM, ?_⟩
  intro q g a hq hg ha
  have hqi (i : Fin m) : ‖wkMultiplication k (q i)‖ ≤ C :=
    norm_wkMultiplication_coefficient_le D hD (q i) (hq i)
  refine ⟨(norm_sobolevVectorCross_le q C hC hqi).trans hBmC,
    (norm_wkMultiplication_coefficient_le D hD g hg).trans hBC,
    (norm_wkMultiplication_coefficient_le D hD a ha).trans hBC, ?_⟩
  intro i
  refine ⟨(hqi i).trans hBC, ?_⟩
  have hp : ‖(ContinuousLinearMap.proj i :
      (Fin m → WholeHk n k) →L[ℝ] WholeHk n k)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro U
    simpa using! (norm_le_pi_norm U i)
  exact hp.trans hB1


end

end WeightedCalderon.Nonlinear
