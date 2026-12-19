module
public import ActualNativeLinearH1FluxLocalEquation
public import NativeMatrixFlux

/-! True AE base/first rows of the CONSTRUCTED native H1 linear flux.
Only actual native W1∞/H2/H1 graphs and the ORIGINAL LOCAL weak law are
inputs. Native finite Lp sums/products identify every row almost everywhere.
No Q/row/PDE certificate. Codex AI; attributed
PDEAtlas genuine multiplier and Mathlib Lp representative algebra reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_native_linear_H1_flux_ae_rows_local_equation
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
      (∀ i,(wkpBaseCoordinateCLM (Q i) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x =>
          (∑ j,wkpBaseCoordinateCLM (A i j) x*
            wkpCoordinateCLM (singleDerivIndex n j) (lowerOrderCLM (by omega : 1≤2) U) x)-
              wkpBaseCoordinateCLM (F i) x) ∧
      (∀ i t,(wkpCoordinateCLM (singleDerivIndex n t) (Q i) :
          EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] fun x =>
        (∑ j,(wkpBaseCoordinateCLM (A i j) x*
            wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j) x+
          wkpCoordinateCLM (singleDerivIndex n t) (A i j) x*
            wkpCoordinateCLM (singleDerivIndex n j) (lowerOrderCLM (by omega : 1≤2) U) x))-
              wkpCoordinateCLM (singleDerivIndex n t) (F i) x) ∧
      ∀ V : H10SpaceOn n Ω,
        (∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) →
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪q,baseCoordCLM V⟫_ℝ := by
  classical
  obtain ⟨Q,hQB,hQD,hQLocal⟩ :=
    exists_actual_native_linear_H1_flux_local_equation hΩ A F U hTrace S q hWeak
  let u : H¹(Ω) := lowerOrderCLM (by omega : 1≤2) U
  let a := fun i j => wkpBaseCoordinateCLM (A i j)
  refine ⟨Q,?_,?_,hQLocal⟩
  · intro i
    rw [hQB i]
    let P (j : Fin n) := multiplicationCoefficientOperator a i j
      (wkpCoordinateCLM (singleDerivIndex n j) u)
    have hSum := Lp.coeFn_fun_finsetSum Finset.univ P
    have hProd := ae_all_iff.mpr (fun j : Fin n =>
      multiplicationCoefficientOperator_apply_ae a i j (wkpCoordinateCLM (singleDerivIndex n j) u))
    filter_upwards [Lp.coeFn_sub (∑ j,P j) (wkpBaseCoordinateCLM (F i)),hSum,hProd]
      with x hSub hSumX hProdX
    change ((∑ j,P j)-wkpBaseCoordinateCLM (F i)) x=_
    rw [hSub,Pi.sub_apply,hSumX]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hProdX j)
  · intro i t
    rw [hQD i t]
    let P (j : Fin n) : DerivLp n 2 Ω :=
      wkpBaseCoordinateCLM (A i j) •
        wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j)+
      wkpCoordinateCLM (singleDerivIndex n t) (A i j) •
        wkpCoordinateCLM (singleDerivIndex n j) u
    have hPair (j : Fin n) : (P j : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x =>
          wkpBaseCoordinateCLM (A i j) x*
            wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j) x+
          wkpCoordinateCLM (singleDerivIndex n t) (A i j) x*
            wkpCoordinateCLM (singleDerivIndex n j) u x := by
      filter_upwards [Lp.coeFn_add
        (wkpBaseCoordinateCLM (A i j) •
          wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j))
        (wkpCoordinateCLM (singleDerivIndex n t) (A i j) •
          wkpCoordinateCLM (singleDerivIndex n j) u),
        Lp.coeFn_lpSMul (r := 2) (wkpBaseCoordinateCLM (A i j))
          (wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j)),
        Lp.coeFn_lpSMul (r := 2) (wkpCoordinateCLM (singleDerivIndex n t) (A i j))
          (wkpCoordinateCLM (singleDerivIndex n j) u)] with x hAdd hM1 hM2
      simpa only [P,Pi.add_apply,Pi.smul_apply',smul_eq_mul] using
        hAdd.trans (congrArg₂ (fun b c : ℝ => b+c) hM1 hM2)
    have hSum := Lp.coeFn_fun_finsetSum Finset.univ P
    have hPairs := ae_all_iff.mpr hPair
    filter_upwards [Lp.coeFn_sub (∑ j,P j) (wkpCoordinateCLM (singleDerivIndex n t) (F i)),
      hSum,hPairs] with x hSub hSumX hPairsX
    change ((∑ j,P j)-wkpCoordinateCLM (singleDerivIndex n t) (F i)) x=_
    rw [hSub,Pi.sub_apply,hSumX]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hPairsX j)

end WeightedCalderon.CriticalRegularity
