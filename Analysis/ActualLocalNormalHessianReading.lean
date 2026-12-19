module
public import ActualLocalScalarHessianEquation
public import ActualNormalHessianAlgebraHolder
import Mathlib.Tactic
/-! The original scalar weak equation and actual H2 mixed rows recover the
missing normal Hessian entry. Only genuine tangential rows are supplied.
All native representatives are used almost everywhere on the true room;
there is no derivative of the scalar source or normal-Hessian certificate.
Codex AI, reusing attributed native product/locality and mixed weak jets. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem actual_local_normal_hessian_reading
    (A : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 ∞ (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (f0 : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (O : Set E) (hO : IsOpen O)
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∉O → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=⟪f0,baseCoordCLM V⟫_ℝ)
    (a da : Fin (m+1)→Fin (m+1)→E→ℝ)
    (G : Fin (m+1)→E→ℝ) (f : E→ℝ)
    (H : {i : Fin (m+1) // i≠Fin.last m}→Fin (m+1)→E→ℝ)
    (hA : ∀ i j,(wkpBaseCoordinateCLM (A i j) : E→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩O)] a i j)
    (hDa : ∀ i j,(wkpCoordinateCLM (singleDerivIndex (m+1) i) (A i j) : E→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩O)] da i j)
    (hG : ∀ j,(wkpBaseCoordinateCLM (h2FirstDerivativeFamily U j) : E→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩O)] G j)
    (hf : (f0 : E→ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩O)] f)
    (hH : ∀ i j,H i j
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩O)]
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM i.val U))
    (hNormal : ∀ x∈HalfSpace.upper (m+1)∩O,
      a (Fin.last m) (Fin.last m) x≠0) :
    (fun x => (-f x-(∑ i,∑ j,da i j x*G j x)-
      (∑ i,∑ j,a i j x*actualTangentHessianFill H i j x))/
        a (Fin.last m) (Fin.last m) x)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩O)]
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m))
          (h2FirstDerivativeFamily U (Fin.last m)) := by
  classical
  let n := Fin.last m
  let D2 := fun i j => wkpCoordinateCLM (singleDerivIndex (m+1) i)
    (h2FirstDerivativeFamily U j)
  have hMixed (i j : Fin (m+1)) :
      D2 i j=wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM i U) := by
    change U.val (derivativeWordIndex [j] _ (singleDerivIndex (m+1) i))=
      U.val (derivativeWordIndex [i] _ (singleDerivIndex (m+1) j))
    rw [derivativeWordIndex_singleDerivIndex_comm (n := m+1) (m := 2) j i
      (by norm_num)]
  have hPDE := actual_local_scalar_H2_hessian_equation A U hTrace f0 O hO hWeak
  dsimp only at hPDE
  have hAA := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA i))
  have hDA := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hDa i))
  have hGA := ae_all_iff.mpr hG
  have hHA := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hH i))
  filter_upwards [hPDE,hAA,hDA,hGA,hf,hHA,
    ae_restrict_mem (μ := volume) ((HalfSpace.isOpen_upper (m+1)).inter hO).measurableSet]
      with x hpde ha hd hg hfx hh hx
  have hOff (i j : Fin (m+1)) (hij : ¬(i=n ∧ j=n)) :
      D2 i j x=actualTangentHessianFill H i j x := by
    by_cases hi : i=Fin.last m
    · have hj : j≠Fin.last m := by
        intro hj
        exact hij ⟨hi,hj⟩
      subst i
      have ht := (hh ⟨j,hj⟩ (Fin.last m)).symm
      change D2 (Fin.last m) j x=H ⟨j,hj⟩ (Fin.last m) x at ht
      simpa [actualTangentHessianFill,hj] using ht
    · rw [hMixed i j]
      simpa only [actualTangentHessianFill,dif_neg hi] using (hh ⟨i,hi⟩ j).symm
  have hNN : actualTangentHessianFill H n n x=0 := by
    simp [n,actualTangentHessianFill]
  have hTerm (i j : Fin (m+1)) :
      a i j x*D2 i j x=
        a i j x*actualTangentHessianFill H i j x+
          (if i=n then (if j=n then a n n x*D2 n n x else 0) else 0) := by
    by_cases hi : i=n
    · subst i
      by_cases hj : j=n
      · subst j
        simp [hNN]
      · rw [hOff n j (by tauto)]
        simp [hj]
    · rw [hOff i j (by tauto)]
      simp only [if_neg hi,add_zero]
  have hSum :
      (∑ i,∑ j,a i j x*D2 i j x)=
        (∑ i,∑ j,a i j x*actualTangentHessianFill H i j x)+a n n x*D2 n n x := by
    calc
      _ = ∑ i,∑ j,(a i j x*actualTangentHessianFill H i j x+
          (if i=n then (if j=n then a n n x*D2 n n x else 0) else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hTerm i j))
      _ = _ := by simp only [Finset.sum_add_distrib]; simp
  have hRows :
      (∑ i,∑ j,(wkpBaseCoordinateCLM (A i j) x*D2 i j x+
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (A i j) x*
          wkpBaseCoordinateCLM (h2FirstDerivativeFamily U j) x))=
        ∑ i,∑ j,(a i j x*D2 i j x+da i j x*G j x) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [ha i j,hd i j,hg j]
  change f0 x+∑ i,∑ j,(wkpBaseCoordinateCLM (A i j) x*D2 i j x+
    wkpCoordinateCLM (singleDerivIndex (m+1) i) (A i j) x*
      wkpBaseCoordinateCLM (h2FirstDerivativeFamily U j) x)=0 at hpde
  rw [hfx,hRows] at hpde
  simp only [Finset.sum_add_distrib] at hpde
  rw [hSum] at hpde
  change (-f x-(∑ i,∑ j,da i j x*G j x)-
    (∑ i,∑ j,a i j x*actualTangentHessianFill H i j x))/a n n x=D2 n n x
  apply (div_eq_iff (hNormal x hx)).mpr
  nlinarith
end WeightedCalderon.CriticalRegularity
