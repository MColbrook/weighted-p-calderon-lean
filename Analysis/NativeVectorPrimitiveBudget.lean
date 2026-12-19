module

public import NativeVectorPrimitiveSobolev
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

def nativeVectorPrimitiveCoarseConstant (n : ℕ) (α C M B : ℝ) : ℝ :=
  2*(2*C*n+n*M)^2+16*α*(C*(2*(n : ℝ)+B*n)+(n : ℝ)^2*M)+8*α^2*n

theorem nativeVectorPrimitiveCoarseConstant_nonneg {n : ℕ} {α C M B : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    0 ≤ nativeVectorPrimitiveCoarseConstant n α C M B := by
  dsimp only [nativeVectorPrimitiveCoarseConstant]
  positivity

theorem nativeVectorPrimitiveCutoffBudget_le_coarse {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {α C M B βnorm κ D : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hβ0 : 0 ≤ βnorm) (hβ : βnorm ≤ B) (hκ0 : -1 ≤ κ) (hκ1 : κ ≤ 1) (hD : 1 ≤ D)
    (k : Fin n) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : ‖testFunctionLpTop (Ω := V) η‖ ≤ 1)
    (hd : ∀ i,‖partialTestFunctionLpTop (Ω := V) η i‖ ≤ D)
    (he : ∀ i,‖partialTestFunctionLpTop (Ω := V)
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k‖ ≤ D) :
    nativeVectorPrimitiveCutoffBudget (V := V) α C M βnorm κ k η ≤
      nativeVectorPrimitiveCoarseConstant n α C M B*D^2 := by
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
  have hP0 : 0 ≤ 2*C*(∑ i : Fin n,d i)+q*((n : ℝ)*M) := by positivity
  have hP : 2*C*(∑ i : Fin n,d i)+q*((n : ℝ)*M) ≤
      (2*C*n+n*M)*D := by
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*C)
    have h2 : q*((n : ℝ)*M) ≤ ((n : ℝ)*M)*D := by
      calc
        _ ≤ 1*((n : ℝ)*M) := mul_le_mul_of_nonneg_right hη (by positivity)
        _ ≤ _ := by
          simpa only [one_mul,mul_one] using
            mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (n : ℝ)*M)
    nlinarith only [h1,h2]
  have hPSq := pow_le_pow_left₀ hP0 hP 2
  have hLoadCross : q*((n : ℝ)*M)*(∑ i : Fin n,d i) ≤ (n : ℝ)^2*M*D^2 := by
    calc
      _ ≤ 1*((n : ℝ)*M)*((n : ℝ)*D) := by gcongr
      _ = (n : ℝ)^2*M*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDsq (by positivity)
  have hInner : C*(d k*(∑ i : Fin n,d i)+q*(∑ i : Fin n,e i)+
      βnorm*q*(∑ i : Fin n,d i))+q*((n : ℝ)*M)*(∑ i : Fin n,d i) ≤
        (C*(2*(n : ℝ)+B*n)+(n : ℝ)^2*M)*D^2 := by
    have hh := add_le_add (mul_le_mul_of_nonneg_left hCross hC) hLoadCross
    exact hh.trans_eq (by ring)
  have hInner0 : 0 ≤ C*(d k*(∑ i : Fin n,d i)+q*(∑ i : Fin n,e i)+
      βnorm*q*(∑ i : Fin n,d i))+q*((n : ℝ)*M)*(∑ i : Fin n,d i) := by positivity
  have hBody : 4*α*(κ+1)*(C*(d k*(∑ i : Fin n,d i)+q*(∑ i : Fin n,e i)+
      βnorm*q*(∑ i : Fin n,d i))+q*((n : ℝ)*M)*(∑ i : Fin n,d i)) ≤
        8*α*(C*(2*(n : ℝ)+B*n)+(n : ℝ)^2*M)*D^2 := by
    calc
      _ ≤ 4*α*2*((C*(2*(n : ℝ)+B*n)+(n : ℝ)^2*M)*D^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hHeight (by positivity))
          hInner hInner0 (by positivity)
      _ = _ := by ring
  have hTail : 2*α^2*(∑ i : Fin n,(d i)^2)*(κ+1)^2 ≤ 8*α^2*(n : ℝ)*D^2 := by
    calc
      _ ≤ 2*α^2*((n : ℝ)*D^2)*4 := by gcongr
      _ = _ := by ring
  dsimp only [nativeVectorPrimitiveCutoffBudget,nativeVectorPrimitiveCoarseConstant]
  change 2*((2*C*(∑ i : Fin n,d i)+q*((n : ℝ)*M))^2+
      4*α*(κ+1)*(C*(d k*(∑ i : Fin n,d i)+q*(∑ i : Fin n,e i)+
        βnorm*q*(∑ i : Fin n,d i))+q*((n : ℝ)*M)*(∑ i : Fin n,d i)))+
      2*α^2*(∑ i : Fin n,(d i)^2)*(κ+1)^2 ≤ _
  nlinarith only [hPSq,hBody,hTail]

end WeightedCalderon.CriticalRegularity
