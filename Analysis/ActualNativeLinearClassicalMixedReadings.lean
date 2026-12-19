module
public import ActualNativeClassicalFiniteJets
public import ActualLinearTangentialCommutator
public import ActualClosedTangentScalarReading

/-! Genuine local classical readings of native first/mixed H2 rows. A REAL
C1 scalar base determines actual first weak derivatives on an OPEN room.
For the SAME H2 state, true mixed weak-coordinate symmetry and real tangent
scalar value readings determine the tangent Hessian rows. No unknown
Hessian/classical mixed-derivative certificate. Codex AI
Codex AI; attributed Native finite classical weak uniqueness,
PDEAtlas H2 graph commutation and actual gradient-coordinate identity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_H1_first_rows_of_local_C1_base
    {n : ℕ} {p : ENNReal} [Fact (1≤p)]
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) (hSΩ : S⊆Ω)
    (V : W^{1,p}(Ω)) (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiff ℝ 1 v)
    (hBase : (wkpBaseCoordinateCLM V : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n S] v) :
    ∀ j,(wkpCoordinateCLM (singleDerivIndex n j) V : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n S] fun x => fderiv ℝ v x (EuclideanSpace.single j 1) := by
  have hVol : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x∈S → wkpBaseCoordinateCLM V x=v x :=
    (ae_restrict_iff' hS.measurableSet).mp hBase
  have hCondition : ∀ᵐ x ∂domainMeasure n Ω,x∈S → wkpBaseCoordinateCLM V x=v x :=
    ae_restrict_of_ae hVol
  intro j
  have h := actual_native_classical_finite_jet_reading_on_open_room
    hS hSΩ V v hv hCondition (firstDerivIndex n 1 (by omega) j)
  simpa only [firstDerivIndex_one,singleDerivIndex_toList,PDE.iteratedPartialDeriv,PDE.partialDeriv] using h

theorem actual_native_H2_tangent_mixed_rows_of_classical_scalars
    {n : ℕ} {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsOpen S) (hSΩ : S⊆Ω) (normal : Fin n)
    (U : W^{2,2}(Ω)) (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ContDiff ℝ 1 w)
    (hBase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) U) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n S] w)
    (θ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hθ : ∀ t,t≠normal → ContDiff ℝ 1 (θ t))
    (hθRead : ∀ t,t≠normal → EqOn (θ t) (fun x => gradient w x t) S) :
    ∀ t,t≠normal → ∀ j,
      (wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j) :
        EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n S]
          fun x => fderiv ℝ (θ t) x (EuclideanSpace.single j 1) := by
  have hDU := actual_native_H1_first_rows_of_local_C1_base hS hSΩ
    (lowerOrderCLM (by omega : 1≤2) U) w hw hBase
  intro t ht
  have hBaseT : (wkpBaseCoordinateCLM (h2FirstDerivativeFamily U t) :
      EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n S] θ t := by
    rw [h2FirstDerivativeFamily_base]
    filter_upwards [hDU t,ae_restrict_mem hS.measurableSet] with x hx hxS
    have hGradient : gradient w x t=fderiv ℝ w x (EuclideanSpace.single t 1) := by
      simpa only [PDE.partialDeriv] using PDE.gradient_apply_eq_partialDeriv w x t
    exact hx.trans (hGradient.symm.trans (hθRead t ht hxS).symm)
  have hT := actual_native_H1_first_rows_of_local_C1_base hS hSΩ
    (h2FirstDerivativeFamily U t) (θ t) (hθ t ht) hBaseT
  intro j
  have hMixed : wkpCoordinateCLM (singleDerivIndex n t) (h2FirstDerivativeFamily U j)=
      wkpCoordinateCLM (singleDerivIndex n j) (h2FirstDerivativeFamily U t) := by
    change U.val (derivativeWordIndex [j] _ (singleDerivIndex n t))=
      U.val (derivativeWordIndex [t] _ (singleDerivIndex n j))
    rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) j t (by norm_num)]
  rw [hMixed]
  exact hT j

end WeightedCalderon.CriticalRegularity
