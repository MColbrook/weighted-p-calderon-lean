module

public import NativePrimitiveSobolev
public import NativeSecondOrderCutoffBounds

/-!
# Uniform numerical cutoff budget for the singular primitive estimate

The actual native first and second derivative norms of the constructed
cutoff control the exact proved Sobolev budget. Its outside constant
precedes all radii and states; the inverse-gap fourth power is explicit.
No upper bound of the derivative matrix enters the numerical coefficient.
New proof: Codex AI; true compact ball cutoffs and
primitive energy/Sobolev proofs are attributed in their source modules.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

def nativePrimitiveCoarseConstant (n : ℕ) (α C M B : ℝ) : ℝ :=
  8*C^2*(n : ℝ)^2+8*α*M+16*α*C*(2*(n : ℝ)+B*n)+8*α^2*n

theorem nativePrimitiveCoarseConstant_nonneg {n : ℕ} {α C M B : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    0 ≤ nativePrimitiveCoarseConstant n α C M B := by
  dsimp only [nativePrimitiveCoarseConstant]
  positivity

theorem nativePrimitiveCutoffBudget_le_coarse {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {α C M B βnorm κ D : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hβ0 : 0 ≤ βnorm) (hβ : βnorm ≤ B) (hκ0 : -1 ≤ κ) (hκ1 : κ ≤ 1) (hD : 1 ≤ D)
    (k : Fin n) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : ‖testFunctionLpTop (Ω := V) η‖ ≤ 1)
    (hd : ∀ i,‖partialTestFunctionLpTop (Ω := V) η i‖ ≤ D)
    (he : ∀ i,‖partialTestFunctionLpTop (Ω := V)
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k‖ ≤ D) :
    nativePrimitiveCutoffBudget (V := V) α C M βnorm κ k η ≤
      nativePrimitiveCoarseConstant n α C M B*D^2 := by
  let d (i : Fin n) : ℝ := ‖partialTestFunctionLpTop (Ω := V) η i‖
  let e (i : Fin n) : ℝ := ‖partialTestFunctionLpTop (Ω := V)
    (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k‖
  let q : ℝ := ‖testFunctionLpTop (Ω := V) η‖
  have hD0 : 0 ≤ D := by linarith
  have hDsq : D ≤ D^2 := by nlinarith
  have hDsq1 : 1 ≤ D^2 := by nlinarith
  have hsum : (∑ i : Fin n,d i) ≤ (n : ℝ)*D :=
    (Finset.sum_le_sum (fun i _ => hd i)).trans_eq (by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul])
  have hsum0 : 0 ≤ (∑ i : Fin n,d i) := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsumSq := pow_le_pow_left₀ hsum0 hsum 2
  have hdSq : (∑ i : Fin n,(d i)^2) ≤ (n : ℝ)*D^2 :=
    (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hd i) 2)).trans_eq
      (by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul])
  have heSum : (∑ i : Fin n,e i) ≤ (n : ℝ)*D :=
    (Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul])
  have hqSq : q^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hη 2
  have hHeight0 : 0 ≤ κ+1 := by linarith
  have hHeight : κ+1 ≤ 2 := by linarith
  have hHeightSq : (κ+1)^2 ≤ 4 := by nlinarith
  have hCross : d k*(∑ i : Fin n,d i)+q*(∑ i : Fin n,e i)+βnorm*q*(∑ i : Fin n,d i) ≤
      (2*(n : ℝ)+B*n)*D^2 := by
    have hfirst : d k*(∑ i : Fin n,d i) ≤ (n : ℝ)*D^2 := by
      calc
        _ ≤ D*((n : ℝ)*D) := mul_le_mul (hd k) hsum hsum0 hD0
        _ = _ := by ring
    have hsecond : q*(∑ i : Fin n,e i) ≤ (n : ℝ)*D^2 := by
      calc
        _ ≤ 1*((n : ℝ)*D) := mul_le_mul hη heSum
          (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
        _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_left hDsq (Nat.cast_nonneg n)
    have hthird : βnorm*q*(∑ i : Fin n,d i) ≤ B*(n : ℝ)*D^2 := by
      calc
        _ ≤ B*1*((n : ℝ)*D) := by gcongr
        _ ≤ _ := by
          simpa only [mul_one,mul_assoc] using
            mul_le_mul_of_nonneg_left hDsq (mul_nonneg hB (Nat.cast_nonneg n))
    nlinarith only [hfirst,hsecond,hthird]
  have hForce : M*(κ+1)*q^2 ≤ 2*M*D^2 := by
    calc
      _ ≤ M*2*1 := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hDsq1 (by positivity : 0 ≤ 2*M)]
  have hCrossHeight : 2*C*(κ+1)*
      (d k*(∑ i : Fin n,d i)+q*(∑ i : Fin n,e i)+βnorm*q*(∑ i : Fin n,d i)) ≤
        4*C*(2*(n : ℝ)+B*n)*D^2 := by
    calc
      _ ≤ 2*C*2*((2*(n : ℝ)+B*n)*D^2) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hHeight (by positivity)
        · exact hCross
        · positivity

        · positivity
      _ = _ := by ring
  have hTail : 2*α^2*(∑ i : Fin n,(d i)^2)*(κ+1)^2 ≤ 8*α^2*(n : ℝ)*D^2 := by
    calc
      _ ≤ 2*α^2*((n : ℝ)*D^2)*4 := by gcongr
      _ = _ := by ring
  have hFirst := mul_le_mul_of_nonneg_left hsumSq (by positivity : 0 ≤ 8*C^2)
  have hBody := mul_le_mul_of_nonneg_left (add_le_add hForce hCrossHeight) (by positivity : 0 ≤ 4*α)
  dsimp only [nativePrimitiveCutoffBudget,nativePrimitiveCoarseConstant]
  change 2*(4*C^2*(∑ i : Fin n,d i)^2+2*α*(M*(κ+1)*q^2+
    2*C*(κ+1)*(d k*(∑ i : Fin n,d i)+q*(∑ i : Fin n,e i)+βnorm*q*(∑ i : Fin n,d i))))+
      2*α^2*(∑ i : Fin n,(d i)^2)*(κ+1)^2 ≤ _
  nlinarith only [hFirst,hBody,hTail]


end WeightedCalderon.CriticalRegularity
