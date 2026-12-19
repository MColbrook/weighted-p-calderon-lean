module
public import ActualLinearTangentialCommutator
public import PDE.Elliptic.Variational.DivergenceForm

/-! ACTUAL H1 linear flux from native W1-infinity coefficients, the SAME H2
state and H1 vector load. Native multiplier products give every base/first
row exactly; the ORIGINAL LOCAL scalar+vector weak law gives the local
divergence law for Q=A DU-F. No Q/row/divergence certificate is supplied.
Codex AI; attributed PDEAtlas genuine H1 product,
native H2 derivative family and Native's actual matrix flux algebra reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_native_linear_H1_flux_local_equation
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (A : Fin n → Fin n → W^{1,∞}(Ω)) (F : Fin n → H¹(Ω)) (U : W^{2,2}(Ω))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (S : Set (EuclideanSpace ℝ (Fin n))) (q : DerivLp n 2 Ω)
    (hWeak : ∀ V : H10SpaceOn n Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
        (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+⟪q,baseCoordCLM V⟫_ℝ) :
    ∃ Q : Fin n → H¹(Ω),
      (∀ i,wkpBaseCoordinateCLM (Q i)=
        (∑ j,multiplicationCoefficientOperator
          (fun l j => wkpBaseCoordinateCLM (A l j)) i j
            (wkpCoordinateCLM (singleDerivIndex n j) (lowerOrderCLM (by omega : 1≤2) U)))-
          wkpBaseCoordinateCLM (F i)) ∧
      (∀ i t,wkpCoordinateCLM (singleDerivIndex n t) (Q i)=
        (∑ j,(wkpBaseCoordinateCLM (A i j) •
            wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j)+
          wkpCoordinateCLM (singleDerivIndex n t) (A i j) •
            wkpCoordinateCLM (singleDerivIndex n j) (lowerOrderCLM (by omega : 1≤2) U)))-
          wkpCoordinateCLM (singleDerivIndex n t) (F i)) ∧
      ∀ V : H10SpaceOn n Ω,
        (∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) →
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪q,baseCoordCLM V⟫_ℝ := by
  classical
  let u : H¹(Ω) := lowerOrderCLM (by omega : 1≤2) U
  let a := fun i j => wkpBaseCoordinateCLM (A i j)
  let Q : Fin n → H¹(Ω) := fun i =>
    (∑ j,w1TopMultiplierCLM hΩ (A i j) (h2FirstDerivativeFamily U j))-F i
  have hQB (i : Fin n) : wkpBaseCoordinateCLM (Q i)=
      (∑ j,multiplicationCoefficientOperator a i j
        (wkpCoordinateCLM (singleDerivIndex n j) u))-wkpBaseCoordinateCLM (F i) := by
    simp only [Q,map_sub,map_sum,native_w1Top_product_base,h2FirstDerivativeFamily_base]
    rfl
  have hQD (i t : Fin n) : wkpCoordinateCLM (singleDerivIndex n t) (Q i)=
      (∑ j,(wkpBaseCoordinateCLM (A i j) •
          wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j)+
        wkpCoordinateCLM (singleDerivIndex n t) (A i j) •
          wkpCoordinateCLM (singleDerivIndex n j) u))-
        wkpCoordinateCLM (singleDerivIndex n t) (F i) := by
    simp only [Q,map_sub,map_sum,native_w1Top_product_coordinate,h2FirstDerivativeFamily_base]
    rfl
  refine ⟨Q,hQB,hQD,?_⟩
  intro V hSupport
  have h := hWeak V hSupport
  simp only [variableCoeffForm_apply] at h
  simp only [hQB,inner_sub_left,sum_inner,Finset.sum_sub_distrib]
  exact sub_eq_iff_eq_add'.mpr h

end WeightedCalderon.CriticalRegularity
