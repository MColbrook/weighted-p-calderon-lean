module
public import ActualNativeLinearFluxAEReadings
public import ActualNativeLinearClassicalMixedReadings
public import ActualFiniteLinearFluxTangentRowsHolder

/-! ORIGINAL LOCAL linear weak law to actual native H1 flux with genuine
classical base and tangent-row readings. Real scalar coefficient/base
readings determine native first rows by weak uniqueness; SAME H2 mixed-row
symmetry and real tangent scalars determine the mixed terms. No Q/row/PDE
or unknown Hessian certificate. Codex AI;
attributed Native actual multiplier/weak uniqueness and PDEAtlas graph
commutation are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_native_linear_H1_flux_classical_rows_local_equation
    {Ω S : Set X} (hΩ : IsOpen Ω) (hS : IsOpen S) (hSΩ : S⊆Ω)
    (normal : Fin n)
    (A : Fin n → Fin n → W^{1,∞}(Ω)) (F : Fin n → H¹(Ω)) (U : W^{2,2}(Ω))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (q : DerivLp n 2 Ω)
    (hWeak : ∀ V : H10SpaceOn n Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
        (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+⟪q,baseCoordCLM V⟫_ℝ)
    (a : Fin n → Fin n → X → ℝ) (f θ : Fin n → X → ℝ)
    (w : X → ℝ) (G : X → X)
    (ha : ∀ i j,ContDiff ℝ 1 (a i j)) (hf : ∀ i,ContDiff ℝ 1 (f i))
    (hw : ContDiff ℝ 1 w) (hθ : ∀ t,t≠normal → ContDiff ℝ 1 (θ t))
    (hAB : ∀ i j,(wkpBaseCoordinateCLM (A i j) : X → ℝ)=ᵐ[domainMeasure n S] a i j)
    (hFB : ∀ i,(wkpBaseCoordinateCLM (F i) : X → ℝ)=ᵐ[domainMeasure n S] f i)
    (hUB : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) U) : X → ℝ)
      =ᵐ[domainMeasure n S] w)
    (hGRead : EqOn G (gradient w) S)
    (hθRead : ∀ t,t≠normal → EqOn (θ t) (fun x => gradient w x t) S) :
    ∃ Q : Fin n → H¹(Ω),
      (∀ i,(wkpBaseCoordinateCLM (Q i) : X → ℝ)=ᵐ[domainMeasure n S]
        fun x => (∑ j,a i j x*gradient w x j)-f i x) ∧
      (∀ t,t≠normal → ∀ i,
        (wkpCoordinateCLM (singleDerivIndex n t) (Q i) : X → ℝ)=ᵐ[domainMeasure n S]
          actualFiniteLinearFluxTangentRow a f G θ t i) ∧
      ∀ V : H10SpaceOn n Ω,
        (∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) →
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪q,baseCoordCLM V⟫_ℝ := by
  classical
  obtain ⟨Q,hQB,hQD,hQLaw⟩ :=
    exists_actual_native_linear_H1_flux_ae_rows_local_equation hΩ A F U hTrace S q hWeak
  have hSub : domainMeasure n S≤domainMeasure n Ω := domainMeasure_le hSΩ
  have hDU := actual_native_H1_first_rows_of_local_C1_base hS hSΩ
    (lowerOrderCLM (by omega : 1≤2) U) w hw hUB
  have hMixed := actual_native_H2_tangent_mixed_rows_of_classical_scalars
    hS hSΩ normal U w hw hUB θ hθ hθRead
  have hDA := fun i j => actual_native_H1_first_rows_of_local_C1_base
    hS hSΩ (A i j) (a i j) (ha i j) (hAB i j)
  have hDF := fun i => actual_native_H1_first_rows_of_local_C1_base
    hS hSΩ (F i) (f i) (hf i) (hFB i)
  have hABAll := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hAB i))
  have hDUAll := ae_all_iff.mpr hDU
  refine ⟨Q,?_,?_,hQLaw⟩
  · intro i
    filter_upwards [(hQB i).filter_mono (ae_mono hSub),hABAll,hDUAll,hFB i]
      with x hq hab hdu hf
    rw [hq,hf]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hd : wkpCoordinateCLM (singleDerivIndex n j)
        (lowerOrderCLM (by omega : 1≤2) U) x=gradient w x j :=
      (hdu j).trans (by
        simpa only [PDE.partialDeriv] using (PDE.gradient_apply_eq_partialDeriv w x j).symm)
    rw [hab i j,hd]
  · intro t ht i
    have hDAAll := ae_all_iff.mpr (fun j => hDA i j t)
    have hMixedAll := ae_all_iff.mpr (fun j => hMixed t ht j)
    filter_upwards [(hQD i t).filter_mono (ae_mono hSub),hABAll,hDUAll,
      hDAAll,hMixedAll,hDF i t,ae_restrict_mem hS.measurableSet]
      with x hq hab hdu hda hmix hdf hx
    rw [hq]
    change (∑ j,(wkpBaseCoordinateCLM (A i j) x*
        wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j) x+
      wkpCoordinateCLM (singleDerivIndex n t) (A i j) x*
        wkpCoordinateCLM (singleDerivIndex n j) (lowerOrderCLM (by omega : 1≤2) U) x))-
      wkpCoordinateCLM (singleDerivIndex n t) (F i) x=
        (∑ j,((fderiv ℝ (a i j) x (EuclideanSpace.single t 1))*(G x j)+
          a i j x*(fderiv ℝ (θ t) x (EuclideanSpace.single j 1))))-
            fderiv ℝ (f i) x (EuclideanSpace.single t 1)
    rw [hdf]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hd : wkpCoordinateCLM (singleDerivIndex n j)
        (lowerOrderCLM (by omega : 1≤2) U) x=G x j := by
      have hGradient : fderiv ℝ w x (EuclideanSpace.single j 1)=gradient w x j := by
        simpa only [PDE.partialDeriv] using (PDE.gradient_apply_eq_partialDeriv w x j).symm
      exact (hdu j).trans (hGradient.trans
        (congrArg (fun v : X => v j) (hGRead hx)).symm)
    rw [hab i j,hmix j,hda j,hd]
    ring

end WeightedCalderon.CriticalRegularity
