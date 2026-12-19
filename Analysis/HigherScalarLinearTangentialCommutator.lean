module
public import ActualScalarLinearTangentialCommutator
public import NativeHigherTangentialH10
public import PDE.Spaces.Sobolev.Calculus.Product.HigherOrderOperator

/-! A genuine one-order linear tangential bootstrap with higher Sobolev
forcing. The new load is CONSTRUCTED in W^{r,2} by actual higher-order
products from A,F in order r+1 and the SAME order r+2 unknown graph.
The original scalar W(r,2) forcing is retained as the EXACT -delta_ik f term.
Its base is the actual scalar+vector commutator from the original weak law.
No differentiated PDE or regularity certificate for the new load is input.
Codex AI; attributed native higher products, trace and graph proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_higher_scalar_linear_tangential_commutator
    {r : ℕ} (hr : 0<r)
    (A : Fin n → Fin n → W^{r+1,∞}(HalfSpace.upper n))
    (F : Fin n → W^{r+1,2}(HalfSpace.upper n))
    (U : W^{r+2,2}(HalfSpace.upper n))
    (f : W^{r,2}(HalfSpace.upper n))
    (hTrace : lowerOrderCLM (n := n) (k := 1) (m := r+2) (p := 2)
      (Ω := HalfSpace.upper n) (by omega) U∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule)
    (hWeak : ∀ V : H10SpaceOn n (HalfSpace.upper n),
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤r+2) U,hTrace⟩ V=
        (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+
          ⟪wkpBaseCoordinateCLM f,baseCoordCLM V⟫_ℝ)
    (k : Fin n) (hk : k≠PDE.Common.lastIndex (n := n)) :
    let T := derivativeWordCLM (n := n) (m := r+2) (r := r+1) (p := 2)
      (Ω := HalfSpace.upper n) [k] (by simp only [List.length_singleton]; omega) U
    ∃ hT : lowerOrderCLM (n := n) (k := 1) (m := r+1) (p := 2)
        (Ω := HalfSpace.upper n) (by omega) T∈
          (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule,
      ∃ S : Fin n → W^{r,2}(HalfSpace.upper n),
        (∀ i,S i=
          derivativeWordCLM (n := n) (m := r+1) (r := r) (p := 2)
            (Ω := HalfSpace.upper n) [k] (by simp only [List.length_singleton]; omega) (F i)-
          (∑ j,wkTopProduct hr (HalfSpace.isOpen_upper (n := n))
            (derivativeWordCLM (n := n) (m := r+1) (r := r) (p := ∞)
              (Ω := HalfSpace.upper n) [k] (by simp only [List.length_singleton]; omega) (A i j))
            (derivativeWordCLM (n := n) (m := r+2) (r := r) (p := 2)
              (Ω := HalfSpace.upper n) [j] (by simp only [List.length_singleton]; omega) U))-(if i=k then f else 0)) ∧
        ∀ V : H10SpaceOn n (HalfSpace.upper n),
          variableCoeffForm
            (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
            ⟨lowerOrderCLM (by omega : 1≤r+1) T,hT⟩ V=
              ∑ i,⟪wkpBaseCoordinateCLM (S i),derivCoordCLM i V⟫_ℝ := by
  dsimp only
  let T := derivativeWordCLM (n := n) (m := r+2) (r := r+1) (p := 2)
    (Ω := HalfSpace.upper n) [k] (by simp only [List.length_singleton]; omega) U
  let A1 (i j : Fin n) : W^{1,∞}(HalfSpace.upper n) :=
    lowerOrderCLM (by omega : 1≤r+1) (A i j)
  let F1 (i : Fin n) : H¹(HalfSpace.upper n) :=
    lowerOrderCLM (by omega : 1≤r+1) (F i)
  let U2 : W^{2,2}(HalfSpace.upper n) := lowerOrderCLM (by omega : 2≤r+2) U
  have hUbase : lowerOrderCLM (by omega : 1≤2) U2=
      lowerOrderCLM (by omega : 1≤r+2) U := by
    exact lowerOrderCLM_trans_apply (n := n) (r := 1) (k := 2) (m := r+2)
      (p := 2) (Ω := HalfSpace.upper n) (by omega) (by omega) U
  have hTrace2 : lowerOrderCLM (by omega : 1≤2) U2∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
    rw [hUbase]
    exact hTrace
  have hUId : (⟨lowerOrderCLM (by omega : 1≤2) U2,hTrace2⟩ :
      H10SpaceOn n (HalfSpace.upper n))=
      ⟨lowerOrderCLM (by omega : 1≤r+2) U,hTrace⟩ := Subtype.ext hUbase
  have hWeak2 : ∀ V : H10SpaceOn n (HalfSpace.upper n),
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A1 i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U2,hTrace2⟩ V=
        (∑ i,⟪wkpBaseCoordinateCLM (F1 i),derivCoordCLM i V⟫_ℝ)+
          ⟪wkpBaseCoordinateCLM f,baseCoordCLM V⟫_ℝ := by
    intro V
    simpa [A1,F1,hUId] using! hWeak V
  obtain ⟨T1,hT1,S1,hS1,hEq1⟩ :=
    exists_actual_scalar_linear_tangential_commutator_equation A1 F1 U2 hTrace2
      (wkpBaseCoordinateCLM f) hWeak2 k hk
  have hTbase : lowerOrderCLM (by omega : 1≤r+1) T=
      (T1 : H¹(HalfSpace.upper n)) := by
    calc
      _ = derivativeWordCLM (n := n) (m := r+2) (r := 1) (p := 2)
          (Ω := HalfSpace.upper n) [k] (by simp) U := by
        exact lowerOrderCLM_derivativeWordCLM_apply
          (n := n) (m := r+2) (r := 1) (s := r+1) (p := 2)
          (Ω := HalfSpace.upper n) (by omega) [k] (by simp only [List.length_singleton]; omega) U
      _ = partialDerivCLM k U2 := by
        symm
        exact derivativeWordCLM_lowerOrderCLM_apply
          (n := n) (m := r+2) (r := 1) (s := 2) (p := 2)
          (Ω := HalfSpace.upper n) (by omega) [k] (by simp) U
      _ = _ := hT1.symm
  have hTzero : lowerOrderCLM (by omega : 1≤r+1) T∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
    rw [hTbase]
    exact T1.property
  let S : Fin n → W^{r,2}(HalfSpace.upper n) := fun i =>
    derivativeWordCLM (n := n) (m := r+1) (r := r) (p := 2)
      (Ω := HalfSpace.upper n) [k] (by simp only [List.length_singleton]; omega) (F i)-
    (∑ j,wkTopProduct hr (HalfSpace.isOpen_upper (n := n))
      (derivativeWordCLM (n := n) (m := r+1) (r := r) (p := ∞)
        (Ω := HalfSpace.upper n) [k] (by simp only [List.length_singleton]; omega) (A i j))
      (derivativeWordCLM (n := n) (m := r+2) (r := r) (p := 2)
        (Ω := HalfSpace.upper n) [j] (by simp only [List.length_singleton]; omega) U))-(if i=k then f else 0)
  have hSbase (i : Fin n) : wkpBaseCoordinateCLM (S i)=S1 i := by
    rw [hS1 i]
    simp only [S,map_sub,map_sum,apply_ite,map_zero]
    simp only [wkpBaseCoordinate_wkTopProduct]
    simp only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,A1,F1,U2,
      derivativeWordCLM_apply,derivativeWordIndex_singleton_baseIndex,
      lowerOrderCLM_apply,DerivIndex.castOrder_singleDerivIndex]
    split_ifs <;> rfl
  refine ⟨hTzero,S,(fun _ => rfl),?_⟩
  intro V
  have hTId : (⟨lowerOrderCLM (by omega : 1≤r+1) T,hTzero⟩ :
      H10SpaceOn n (HalfSpace.upper n))=T1 := Subtype.ext hTbase
  rw [hTId]
  simp only [hSbase]
  simpa [A1] using! hEq1 V

end WeightedCalderon.CriticalRegularity
