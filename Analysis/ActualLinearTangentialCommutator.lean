module
public import ActualTangentialH10LinearizedEquation
public import PDE.Spaces.Sobolev.Calculus.Product.Operator

/-! Genuine linear tangential differentiation with a DIVERGENCE forcing.
The native H1 product constructs Q=A Du-F from the actual H2 graph;
its original zero divergence is differentiated by the true all-H10 identity.
The highest derivatives cancel by actual weak mixed-coordinate symmetry,
leaving exactly D_k F-(D_k A)Du. No differentiated PDE is input.
Codex AI; attributed PDEAtlas Team Apache-2.0 product/trace proofs and
the project's accepted native H1 flux differentiation reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem native_w1Top_product_base (hΩ : IsOpen Ω)
    (A : W^{1,∞}(Ω)) (U : H¹(Ω)) :
    wkpBaseCoordinateCLM (w1TopMultiplierCLM hΩ A U)=
      wkpBaseCoordinateCLM A • wkpBaseCoordinateCLM U := by
  change (w1TopMultiplierCLM hΩ A U).val (baseIndex n 1)=
    A.val (baseIndex n 1) • U.val (baseIndex n 1)
  simp only [w1TopMultiplierCLM_apply_coe,w1TopMultiplierAmbient_base]

theorem native_w1Top_product_coordinate (hΩ : IsOpen Ω)
    (A : W^{1,∞}(Ω)) (U : H¹(Ω)) (k : Fin n) :
    wkpCoordinateCLM (singleDerivIndex n k) (w1TopMultiplierCLM hΩ A U)=
      wkpBaseCoordinateCLM A • wkpCoordinateCLM (singleDerivIndex n k) U+
        wkpCoordinateCLM (singleDerivIndex n k) A • wkpBaseCoordinateCLM U := by
  change (w1TopMultiplierCLM hΩ A U).val (singleDerivIndex n k)=
    A.val (baseIndex n 1) • U.val (singleDerivIndex n k)+
      A.val (singleDerivIndex n k) • U.val (baseIndex n 1)
  simp only [w1TopMultiplierCLM_apply_coe,w1TopMultiplierAmbient_singleDeriv]

theorem exists_actual_linear_tangential_commutator_equation
    [Fact (0<n)]
    (A : Fin n → Fin n → W^{1,∞}(HalfSpace.upper n))
    (F : Fin n → H¹(HalfSpace.upper n))
    (U : W^{2,2}(HalfSpace.upper n))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n))
    (hWeak : ∀ V : H10SpaceOn n (HalfSpace.upper n),
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
        ∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)
    (k : Fin n) (hk : k≠PDE.Common.lastIndex (n := n)) :
    ∃ T : H10SpaceOn n (HalfSpace.upper n),
      (T : H¹(HalfSpace.upper n))=partialDerivCLM k U ∧
      ∃ S : Fin n → DerivLp n 2 (HalfSpace.upper n),
        (∀ i,S i=wkpCoordinateCLM (singleDerivIndex n k) (F i)-
          ∑ j,wkpCoordinateCLM (singleDerivIndex n k) (A i j) •
            wkpCoordinateCLM (singleDerivIndex n j)
              (lowerOrderCLM (by omega : 1≤2) U)) ∧
        ∀ V : H10SpaceOn n (HalfSpace.upper n),
          variableCoeffForm
            (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
            T V=∑ i,⟪S i,derivCoordCLM i V⟫_ℝ := by
  classical
  let hO := HalfSpace.isOpen_upper (n := n)
  let u : H¹(HalfSpace.upper n) := lowerOrderCLM (by omega : 1≤2) U
  let a := fun i j => wkpBaseCoordinateCLM (A i j)
  let Q : Fin n → H¹(HalfSpace.upper n) := fun i =>
    (∑ j,w1TopMultiplierCLM hO (A i j) (h2FirstDerivativeFamily U j))-F i
  have hQB (i : Fin n) : wkpBaseCoordinateCLM (Q i)=
      (∑ j,multiplicationCoefficientOperator a i j
        (wkpCoordinateCLM (singleDerivIndex n j) u))-wkpBaseCoordinateCLM (F i) := by
    simp only [Q,map_sub,map_sum,native_w1Top_product_base,h2FirstDerivativeFamily_base]
    rfl
  have hQWeak (V : H10SpaceOn n (HalfSpace.upper n)) :
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=
        ⟪(0 : DerivLp n 2 (HalfSpace.upper n)),baseCoordCLM V⟫_ℝ := by
    have h := hWeak V
    simp only [variableCoeffForm_apply] at h
    simp only [hQB,inner_sub_left,sum_inner,Finset.sum_sub_distrib,inner_zero_left]
    exact sub_eq_zero.mpr h
  obtain ⟨T,hT⟩ := exists_actual_native_tangential_H2_derivative_H10 U hTrace k hk
  obtain ⟨S,hS,hEq⟩ := exists_actual_native_linearized_H10_equation_from_H1_flux
    Q 0 hQWeak k T a
  have hMixed (j : Fin n) :
      wkpCoordinateCLM (singleDerivIndex n k) (h2FirstDerivativeFamily U j)=
      wkpCoordinateCLM (singleDerivIndex n j) (T : H¹(HalfSpace.upper n)) := by
    rw [hT]
    change U.val (derivativeWordIndex [j] _ (singleDerivIndex n k))=
      U.val (derivativeWordIndex [k] _ (singleDerivIndex n j))
    rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) j k (by norm_num)]
  refine ⟨T,hT,S,?_,hEq⟩
  intro i
  rw [hS i]
  simp only [ite_self,sub_zero,Q,map_sub,map_sum,native_w1Top_product_coordinate,
    hMixed,h2FirstDerivativeFamily_base,Finset.sum_add_distrib]
  change (∑ j,a i j • wkpCoordinateCLM (singleDerivIndex n j) (T : H¹(HalfSpace.upper n)))-
      ((∑ j,a i j • wkpCoordinateCLM (singleDerivIndex n j) (T : H¹(HalfSpace.upper n)))+
        (∑ j,wkpCoordinateCLM (singleDerivIndex n k) (A i j) •
          wkpCoordinateCLM (singleDerivIndex n j) u)-
        wkpCoordinateCLM (singleDerivIndex n k) (F i))=_
  abel

end WeightedCalderon.CriticalRegularity
