module
public import ActualLinearTangentialCommutator
import Mathlib.Tactic
/-! Actual H2 scalar weak solutions have genuine H1 derivative equations
in EVERY coordinate on any actual open domain. No zero trace of the
derivative is assumed. The actual H1 flux and weak mixed graph rows give
literal F_i=-f delta_ik-sum_j(partial_k Aij)partial_j u, with NO Df.
Codex AI; attributed native H1 differentiated pairing, product and Root's
H10 version are reused without changing accepted sources. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem H1_linearized_from_flux
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n→H1SpaceOn n Ω) (f : DerivLp n 2 Ω)
    (hQ : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (k : Fin n) (T : H1SpaceOn n Ω)
    (a : Fin n→Fin n→DerivLp n ∞ Ω) :
    ∃ F : Fin n→DerivLp n 2 Ω,
      (∀ i,F i=(∑ j,multiplicationCoefficientOperator a i j
        (wkpCoordinateCLM (singleDerivIndex n j) T))-
          wkpCoordinateCLM (singleDerivIndex n k) (Q i)-(if i=k then f else 0)) ∧
      ∀ v : H10SpaceOn n Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v=
          ∑ i,⟪F i,derivCoordCLM i v⟫_ℝ := by
  classical
  let S (i : Fin n) : DerivLp n 2 Ω :=
    ∑ j,multiplicationCoefficientOperator a i j (wkpCoordinateCLM (singleDerivIndex n j) T)
  let D (i : Fin n) : DerivLp n 2 Ω := if i=k then f else 0
  let F (i : Fin n) : DerivLp n 2 Ω :=
    S i-wkpCoordinateCLM (singleDerivIndex n k) (Q i)-D i
  refine ⟨F,fun _ => rfl,?_⟩
  intro v
  have hDelta : (∑ i,⟪D i,derivCoordCLM i v⟫_ℝ)=⟪f,derivCoordCLM k v⟫_ℝ := by
    rw [Finset.sum_eq_single k]
    · simp only [D,if_pos rfl]
    · intro i _ hik
      simp only [D,if_neg hik,inner_zero_left]
    · simp
  have hForm : interiorVariableCoeffForm (multiplicationCoefficientOperator a) T v=
      ∑ i,⟪S i,derivCoordCLM i v⟫_ℝ := by
    simp only [interiorVariableCoeffForm_apply,S,sum_inner]
  have hDiff := Extension.native_H1_L2_weak_pairing_differentiated Q f hQ k v
  rw [hForm]
  simp only [F,inner_sub_left,Finset.sum_sub_distrib]
  rw [hDelta]
  linarith

theorem exists_actual_H1_scalar_commutator_from_H2
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (A : Fin n→Fin n→WkpSpaceOn n 1 ∞ Ω)
    (U : WkpSpaceOn n 2 2 Ω) (f : DerivLp n 2 Ω)
    (hWeak : ∀ V : H10SpaceOn n Ω,
      interiorVariableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        (lowerOrderCLM (by omega : 1≤2) U) V=⟪f,baseCoordCLM V⟫_ℝ)
    (k : Fin n) :
    ∃ (T : H1SpaceOn n Ω) (F : Fin n→DerivLp n 2 Ω),
      T=partialDerivCLM k U ∧
      (∀ i,F i=-(∑ j,wkpCoordinateCLM (singleDerivIndex n k) (A i j) •
          wkpCoordinateCLM (singleDerivIndex n j)
            (lowerOrderCLM (by omega : 1≤2) U))-(if i=k then f else 0)) ∧
      ∀ V : H10SpaceOn n Ω,
        interiorVariableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
          T V=∑ i,⟪F i,derivCoordCLM i V⟫_ℝ := by
  classical
  let a := fun i j => wkpBaseCoordinateCLM (A i j)
  let T := partialDerivCLM k U
  let Q : Fin n→H1SpaceOn n Ω := fun i =>
    ∑ j,w1TopMultiplierCLM hΩ (A i j) (h2FirstDerivativeFamily U j)
  have hQB (i : Fin n) : wkpBaseCoordinateCLM (Q i)=
      ∑ j,multiplicationCoefficientOperator a i j
        (wkpCoordinateCLM (singleDerivIndex n j)
          (lowerOrderCLM (by omega : 1≤2) U)) := by
    simp only [Q,map_sum,native_w1Top_product_base,h2FirstDerivativeFamily_base]
    rfl
  have hQWeak (V : H10SpaceOn n Ω) :
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪f,baseCoordCLM V⟫_ℝ := by
    simp only [hQB,sum_inner]
    exact hWeak V
  obtain ⟨F,hF,hEq⟩ := H1_linearized_from_flux Q f hQWeak k T a
  have hMixed (j : Fin n) :
      wkpCoordinateCLM (singleDerivIndex n k) (h2FirstDerivativeFamily U j)=
        wkpCoordinateCLM (singleDerivIndex n j) T := by
    change U.val (derivativeWordIndex [j] _ (singleDerivIndex n k))=
      U.val (derivativeWordIndex [k] _ (singleDerivIndex n j))
    rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) j k (by norm_num)]
  refine ⟨T,F,rfl,?_,hEq⟩
  intro i
  rw [hF i]
  simp only [Q,map_sum,native_w1Top_product_coordinate,hMixed,
    h2FirstDerivativeFamily_base,Finset.sum_add_distrib]
  change (∑ j,a i j • wkpCoordinateCLM (singleDerivIndex n j) T)-
      ((∑ j,a i j • wkpCoordinateCLM (singleDerivIndex n j) T)+
        (∑ j,wkpCoordinateCLM (singleDerivIndex n k) (A i j) •
          wkpCoordinateCLM (singleDerivIndex n j) (lowerOrderCLM (by omega : 1≤2) U)))-
      (if i=k then f else 0)=_
  abel
end WeightedCalderon.CriticalRegularity
