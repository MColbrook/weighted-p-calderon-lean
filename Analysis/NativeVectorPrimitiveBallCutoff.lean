module

public import NativeVectorPrimitiveBudget

/-!
# Genuine ball cutoffs give a uniform fourth-gap primitive budget

One fixed smooth transition constructs the actual compact test on every
nested pair of positive balls. Both actual native derivative orders and
the test infinity norm are controlled simultaneously on every ambient
restriction. The numerical outside constant precedes all radii and
states; only 1+(R-r)^(-4) remains in the displayed bound.
New vector-load adaptation of attributed source: Codex AI; reused actual ball cutoff and
energy budget attributions are retained in the imported modules.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_ball_cutoffs_with_uniform_vector_primitive_budget {n : ℕ}
    {α C M B : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ H0 : ℝ,0 < H0 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r R : ℝ),0 < r → r < R →
      ∃ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ),
        tsupport η.toFun ⊆ ball z R ∧
        (∀ x ∈ closedBall z r,η.toFun x=1) ∧
        (∀ x,0 ≤ η.toFun x ∧ η.toFun x ≤ 1) ∧
        ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (βnorm κ : ℝ),
          0 ≤ βnorm → βnorm ≤ B → -1 ≤ κ → κ ≤ 1 → ∀ k : Fin n,
          nativeVectorPrimitiveCutoffBudget (V := V) α C M βnorm κ k η ≤ H0*(1+1/(R-r)^4) := by
  obtain ⟨D1,D2,hD1,hD2,hCutoff⟩ := exists_ball_cutoffs_with_native_first_second_bounds (n := n)
  let S := D1+D2+1
  let K := nativeVectorPrimitiveCoarseConstant n α C M B
  let H0 := 2*(K+1)*S^2
  have hK : 0 ≤ K := nativeVectorPrimitiveCoarseConstant_nonneg hα hC hM hB
  have hS : 1 ≤ S := by dsimp only [S]; linarith
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hH0 : 0 < H0 := by dsimp only [H0]; positivity
  refine ⟨H0,hH0,?_⟩
  intro z r R hr hrR
  obtain ⟨η,hsupp,hone,hη01,hBounds⟩ := hCutoff z r R hr hrR
  refine ⟨η,hsupp,hone,hη01,?_⟩
  intro V βnorm κ hβ0 hβ hκ0 hκ1 k
  obtain ⟨hq,hd,he⟩ := hBounds V
  let g := R-r
  let v : ℝ := 1/g^2
  let D := S*(1+v)
  have hg : 0 < g := sub_pos.mpr hrR
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hD : 1 ≤ D := by dsimp only [D]; nlinarith only [hS,hv,mul_nonneg hSpos.le hv]
  have hInv : 1/g ≤ 1+v := by
    have hsq := sq_nonneg (1/g-1)
    have heq : (1/g)^2=v := by dsimp only [v]; rw [div_pow]; norm_num
    have hInv0 : 0 ≤ 1/g := by positivity
    nlinarith only [hsq,hInv0,heq]
  have hdD (i : Fin n) : ‖partialTestFunctionLpTop (Ω := V) η i‖ ≤ D := by
    calc
      _ ≤ D1/g := hd i
      _ = D1*(1/g) := by ring
      _ ≤ D1*(1+v) := mul_le_mul_of_nonneg_left hInv hD1.le
      _ ≤ S*(1+v) := mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) (by positivity)
  have heD (i : Fin n) : ‖partialTestFunctionLpTop (Ω := V)
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k‖ ≤ D := by
    calc
      _ ≤ D2/g^2 := he i k
      _ = D2*v := by dsimp only [v]; ring
      _ ≤ S*v := mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) hv
      _ ≤ S*(1+v) := by nlinarith only [hSpos]
  have hBudget := nativeVectorPrimitiveCutoffBudget_le_coarse hα hC hM hB hβ0 hβ hκ0 hκ1 hD k η hq hdD heD
  have hvSq : v^2=1/g^4 := by dsimp only [v]; rw [div_pow,← pow_mul]; norm_num
  have hSq : (1+v)^2 ≤ 2*(1+1/g^4) := by nlinarith only [sq_nonneg (v-1),hvSq]
  have hDSq : D^2 ≤ 2*S^2*(1+1/g^4) := by
    calc
      _ = S^2*(1+v)^2 := by dsimp only [D]; ring
      _ ≤ S^2*(2*(1+1/g^4)) := mul_le_mul_of_nonneg_left hSq (sq_nonneg S)
      _ = _ := by ring
  calc
    _ ≤ K*D^2 := hBudget
    _ ≤ K*(2*S^2*(1+1/g^4)) := mul_le_mul_of_nonneg_left hDSq hK
    _ ≤ H0*(1+1/(R-r)^4) := by
      dsimp only [H0,g]
      nlinarith only [mul_nonneg (sq_nonneg S) (by positivity : 0 ≤ 1+1/(R-r)^4)]


end WeightedCalderon.CriticalRegularity
