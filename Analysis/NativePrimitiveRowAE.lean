module

public import NativePrimitiveScaling

/-!
# Exact equivalence of literal L2 primitive rows and actual a.e. formulas

Actual finite Lp sum, product and subtraction representatives identify
both sides of the genuine primitive row. Lp uniqueness proves the reverse
implication. No equation or regularity estimate is postulated.
Reuse: pinned Lp representative formulas and extensionality.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_primitive_row_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (u : WkpSpaceOn n 1 2 Ω)
    (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i)) :
    ∀ i,∀ᵐ x ∂domainMeasure n Ω,
      (∑ j : Fin n,A i j x*wkpCoordinateCLM (singleDerivIndex n j) u x)=
        wkpCoordinateCLM (singleDerivIndex n k) (H i) x-β x*wkpBaseCoordinateCLM (H i) x := by
  intro i
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin n => A i j • wkpCoordinateCLM (singleDerivIndex n j) u),
    ae_all_iff.mpr (fun j : Fin n => Lp.coeFn_lpSMul (r := (2 : ENNReal)) (A i j)
      (wkpCoordinateCLM (singleDerivIndex n j) u)),
    Lp.coeFn_sub (wkpCoordinateCLM (singleDerivIndex n k) (H i))
      (β • wkpBaseCoordinateCLM (H i)),
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) β (wkpBaseCoordinateCLM (H i))]
    with x hSum hMul hSub hProd
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at hMul hProd
  simp only [Pi.sub_apply] at hSub
  calc
    _ = (∑ j : Fin n,(A i j • wkpCoordinateCLM (singleDerivIndex n j) u : DerivLp n 2 Ω) x) :=
      Finset.sum_congr rfl (fun j _ => (hMul j).symm)
    _ = (∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u : DerivLp n 2 Ω) x := hSum.symm
    _ = (wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i) : DerivLp n 2 Ω) x :=
      congrArg (fun f : DerivLp n 2 Ω => f x) (hRow i)
    _ = _ := by rw [hSub,hProd]

theorem native_primitive_row_of_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (u : WkpSpaceOn n 1 2 Ω)
    (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n)
    (hRow : ∀ i,∀ᵐ x ∂domainMeasure n Ω,
      (∑ j : Fin n,A i j x*wkpCoordinateCLM (singleDerivIndex n j) u x)=
        wkpCoordinateCLM (singleDerivIndex n k) (H i) x-β x*wkpBaseCoordinateCLM (H i) x) :
    ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i) := by
  intro i
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin n => A i j • wkpCoordinateCLM (singleDerivIndex n j) u),
    ae_all_iff.mpr (fun j : Fin n => Lp.coeFn_lpSMul (r := (2 : ENNReal)) (A i j)
      (wkpCoordinateCLM (singleDerivIndex n j) u)),
    hRow i,Lp.coeFn_sub (wkpCoordinateCLM (singleDerivIndex n k) (H i))
      (β • wkpBaseCoordinateCLM (H i)),
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) β (wkpBaseCoordinateCLM (H i))]
    with x hSum hMul hRow hSub hProd
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at hMul hProd
  simp only [Pi.sub_apply] at hSub
  rw [hSum,hSub,hProd]
  simpa only [hMul] using hRow


end WeightedCalderon.CriticalRegularity
