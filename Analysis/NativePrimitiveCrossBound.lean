module

public import NativePrimitivePairingBounds
public import NativeNegativePrimitiveIntegration

/-!
# Actual negative-tail cross bound from bounded flux primitives

The exact native cross identity is estimated by genuine measure-localized
L2 pairings. Every cutoff first/second derivative, logarithmic drift,
tail norm and cutoff-weighted gradient factor is retained literally.
No upper derivative-matrix norm enters the estimate. The row identity
and primitive point cap are the actual proved source-system outputs,
not desired energy estimates. The remaining numerical absorption and
source/cutoff specialization are separate subsequent steps.
Assembly: Codex AI; reused actual lower-set and
weak integration identities are attributed in their source modules.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem native_negative_tail_primitive_cross_bound {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ)
    (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i))
    (C : ℝ) (hC : 0 ≤ C)
    (hH : ∀ i,∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM (H i) x‖ ≤ C)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    let T := nativeLowerTruncation u κ
    let q : DerivLp n ∞ Ω := testFunctionLpTop η
    let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
    let e (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k
    let m : ℝ := (domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}^(1/2 : ℝ)
    |nativeMatrixBilinear A (fun j => q • wkpCoordinateCLM (singleDerivIndex n j) T)
      (fun i => d i • wkpBaseCoordinateCLM T)| ≤
      C*m*(∑ i : Fin n,‖d i‖)*‖q • wkpCoordinateCLM (singleDerivIndex n k) T‖+
      C*m*‖wkpBaseCoordinateCLM T‖*
        (‖d k‖*(∑ i : Fin n,‖d i‖)+‖q‖*(∑ i : Fin n,‖e i‖)+
          ‖β‖*‖q‖*(∑ i : Fin n,‖d i‖)) := by
  dsimp only
  let T := nativeLowerTruncation u κ
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
  let e (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop
    (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k
  let t := wkpBaseCoordinateCLM T
  let Xk := q • wkpCoordinateCLM (singleDerivIndex n k) T
  let m : ℝ := (domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}^(1/2 : ℝ)
  have hfour (a b c d : ℝ) : |a+(b+c)+d| ≤ (|a|+(|b|+|c|))+|d| := by
    have h1 := abs_add_le a (b+c)
    have h2 := abs_add_le b c
    have h3 := abs_add_le (a+(b+c)) d
    linarith only [h1,h2,h3]
  have hEntry (i : Fin n) :
      |⟪wkpBaseCoordinateCLM (H i),q • (d i • wkpCoordinateCLM (singleDerivIndex n k) T)+
        (d k • (d i • t)+q • (e i • t))⟫_ℝ+
        ⟪β • wkpBaseCoordinateCLM (H i),q • (d i • t)⟫_ℝ| ≤
      C*m*‖d i‖*‖Xk‖+C*m*‖t‖*(‖d k‖*‖d i‖+‖q‖*‖e i‖+‖β‖*‖q‖*‖d i‖) := by
    have h1 := native_abs_inner_lower_derivative_product_le u κ (wkpBaseCoordinateCLM (H i)) q (d i) k C hC (hH i)
    have h2 := native_abs_inner_lower_tail_two_products_le u κ (wkpBaseCoordinateCLM (H i)) (d k) (d i) C hC (hH i)
    have h3 := native_abs_inner_lower_tail_two_products_le u κ (wkpBaseCoordinateCLM (H i)) q (e i) C hC (hH i)
    have h4 : |⟪β • wkpBaseCoordinateCLM (H i),q • (d i • t)⟫_ℝ| ≤
        C*m*(‖β‖*(‖q‖*(‖d i‖*‖t‖))) := by
      rw [Lp.inner_lpSMul_left β]
      exact native_abs_inner_lower_tail_three_products_le u κ (wkpBaseCoordinateCLM (H i)) β q (d i) C hC (hH i)
    rw [inner_add_right,inner_add_right]
    refine (hfour _ _ _ _).trans ?_
    exact (add_le_add (add_le_add h1 (add_le_add h2 h3)) h4).trans_eq (by ring)
  let a : ℝ := C*m*‖Xk‖+C*m*‖t‖*(‖d k‖+‖β‖*‖q‖)
  let b : ℝ := C*m*‖t‖*‖q‖
  have hExact := native_negative_tail_cross_eq_primitive_terms A u κ H β k hRow η hη
  dsimp only at hExact
  rw [hExact]
  calc
    _ ≤ ∑ i : Fin n,|⟪wkpBaseCoordinateCLM (H i),q • (d i • wkpCoordinateCLM (singleDerivIndex n k) T)+
          (d k • (d i • t)+q • (e i • t))⟫_ℝ+
          ⟪β • wkpBaseCoordinateCLM (H i),q • (d i • t)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n,(C*m*‖d i‖*‖Xk‖+C*m*‖t‖*(‖d k‖*‖d i‖+‖q‖*‖e i‖+‖β‖*‖q‖*‖d i‖)) :=
      Finset.sum_le_sum (fun i _ => hEntry i)
    _ = ∑ i : Fin n,(a*‖d i‖+b*‖e i‖) :=
      Finset.sum_congr rfl (fun i _ => by dsimp [a,b]; ring)
    _ = a*(∑ i : Fin n,‖d i‖)+b*(∑ i : Fin n,‖e i‖) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ = _ := by
      dsimp [a,b,m,Xk,t,e,d,q,T]
      ring


end WeightedCalderon.CriticalRegularity
