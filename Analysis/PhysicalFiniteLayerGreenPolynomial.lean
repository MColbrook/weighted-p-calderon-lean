module
public import PhysicalTrialGreenPairing
public import PhysicalNormalBoxGreen
public import PhysicalFiniteLayerFacePairing
public import Proof.CalderonPatch.BoundaryWaveFlux

/-! The actual PHYSICAL nonhomogeneous Green energy of the two real
finite-layer components is exactly the finite polynomial of the true
normal-face coefficients. Native energy, canonical forcing, physical
Jacobian change, support cancellation and phase cancellation have all
been proved in the imported genuine constructions. Face integrability
is derived from the actual smooth metric and compact normal box.
No manifold DirichletData, energy expansion or flux certificate enters.
New Codex AI, adapting the attributed BSD-3-Clause
OpenAICalderon BoundaryWaveFlux finite integral argument (pin606ebcb...),
with Mathlib/PDEAtlas native physical energy and integral foundations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open CalderonPatch.BoundaryLayer
open scoped ContDiff InnerProductSpace Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance physicalFacePolynomialDim : NeZero (m+1) := ⟨by omega⟩

theorem physical_finite_layer_Green_face_polynomial
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (hG : CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric (conductivityMetricField A) Ψ))
    (hN : CalderonPatch.HasNormalMetricBlock 0
      (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) Ψ.source)
    (hside : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (Space (m+1))) ↔ 0 < z 0)
    {l r : Fin (m+1) → ℝ} (hlr : l≤r) (hl0 : l 0=0)
    (hBox : MapsTo (WithLp.toLp 2) (Icc l r) Ψ.source)
    {U : Set (Space m)} (hU : IsOpen U)
    (hFace : MapsTo CalderonPatch.normalFacePoint U Ψ.source)
    (hQU : MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U)
    {ξ : Fin m → ℝ} (Cfs : BoundaryLayerCoefficients ξ U) {K : Set (Space m)}
    (hK : IsClosed K) (hKU : K⊆U)
    (a : Space m → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y∉K,a y=0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) {h : ℝ} (hh : h≠0)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ))
    (hRead : ∀ z∈Ψ.source,φ.toFun (Ψ z)=Cfs.finiteWave a η M h (signedLayerCoordinates.symm z))
    (hSupport : ∀ x∈tsupport φ.toFun,x∈Ψ.target ∧
      (∀ i : Fin (m+1),Ψ.symm x i<r i) ∧ ∀ i : Fin (m+1),i≠0 → l i<Ψ.symm x i) :
    h*physicalComplexMatrixGreen D A hA φ=
      ∑ j ∈ Finset.range (M+1),h^j*
        ∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
          faceEnergyCoefficient (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) Cfs a j
            (WithLp.toLp 2 y) := by
  let G := CalderonN.pullbackMetric (conductivityMetricField A) Ψ
  let Q := Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)
  let zface (y : Fin m → ℝ) := CalderonPatch.normalFacePoint (WithLp.toLp 2 y)
  let read (L : ℂ →L[ℝ] ℝ) (y : Fin m → ℝ) :=
    (physicalComplexTrialComponent φ L).toFun (Ψ (zface y))*
      (CalderonN.chartVolume G (zface y)*
        CalderonN.coordDeriv 0 ((physicalComplexTrialComponent φ L).toFun ∘ Ψ) (zface y))
  have hMap : MapsTo zface Q Ψ.source := hFace.comp hQU
  have hGreen (L : ℂ →L[ℝ] ℝ) :
      physicalMatrixTrialGreen D A hA (physicalComplexTrialComponent φ L)
        (physicalComplexTrialComponent φ L)=-∫ y in Q,read L y := by
    rw [(physicalMatrixTrialGreen_eq_integral D A hA
      (physicalComplexTrialComponent φ L) (physicalComplexTrialComponent φ L)).2]
    exact physical_matrix_Green_normal_box D hn A hA Ψ hΨ hΨi hG hN hside hlr hl0 hBox
      (physicalComplexTrialComponent φ L) (physicalComplexTrialComponent φ L)
      (fun x hx => hSupport x (physicalComplexTrialComponent_tsupport φ L hx))
  have hz : Continuous zface :=
    CalderonPatch.continuous_normalFacePoint.comp (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ))
  have hCont (L : ℂ →L[ℝ] ℝ) : ContinuousOn (read L) Q := by
    have hF : ContDiffOn ℝ ∞ ((physicalComplexTrialComponent φ L).toFun ∘ Ψ) Ψ.source :=
      (physicalComplexTrialComponent φ L).contDiff.comp_contDiffOn hΨ
    have hV := (CalderonN.contDiffOn_metric_volume hG).continuousOn.comp hz.continuousOn hMap
    have hD := (CalderonN.contDiffOn_coordDeriv hF Ψ.open_source 0).continuousOn.comp hz.continuousOn hMap
    exact (hF.continuousOn.comp hz.continuousOn hMap).mul (hV.mul hD)
  have hInt (L : ℂ →L[ℝ] ℝ) : IntegrableOn (read L) Q volume :=
    (hCont L).integrableOn_compact isCompact_Icc
  have hCoef (j : ℕ) : IntegrableOn (fun y : Fin m → ℝ =>
      faceEnergyCoefficient G Cfs a j (WithLp.toLp 2 y)) Q volume :=
    ((continuousOn_faceEnergyCoefficient hU hG hFace Cfs hK a ha ha0 j).comp
      (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).continuousOn hQU).integrableOn_compact isCompact_Icc
  change h*(physicalMatrixTrialGreen D A hA (physicalComplexTrialComponent φ Complex.reCLM)
      (physicalComplexTrialComponent φ Complex.reCLM)+
    physicalMatrixTrialGreen D A hA (physicalComplexTrialComponent φ Complex.imCLM)
      (physicalComplexTrialComponent φ Complex.imCLM))=_
  rw [hGreen,hGreen,←neg_add,←integral_add (hInt _) (hInt _),mul_neg,
    ←integral_const_mul,←integral_neg]
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum _ (fun j _ => (hCoef j).const_mul (h^j))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hzQ
  let y : Space m := WithLp.toLp 2 z
  let E := CalderonN.chartVolume G (zface z)
  have hyS : signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source := by
    simpa only [y,zface,signedLayerCoordinates_face] using hMap hzQ
  have hp : h*((φ.toFun (Ψ (zface z))).re*
        CalderonN.coordDeriv 0 ((physicalComplexTrialComponent φ Complex.reCLM).toFun ∘ Ψ) (zface z)+
      (φ.toFun (Ψ (zface z))).im*
        CalderonN.coordDeriv 0 ((physicalComplexTrialComponent φ Complex.imCLM).toFun ∘ Ψ) (zface z))=
      ∑ j ∈ Finset.range (M+1),h^j*((starRingEnd ℂ) (a y)*Cfs.traceCoefficient a j y).re := by
    simpa only [zface,y,signedLayerCoordinates_face] using
      physical_finite_layer_face_normal_pairing Ψ hU Cfs hK hKU a ha ha0 η M hh φ hRead y hyS
  calc
    _ = -E*(h*((φ.toFun (Ψ (zface z))).re*
        CalderonN.coordDeriv 0 ((physicalComplexTrialComponent φ Complex.reCLM).toFun ∘ Ψ) (zface z)+
      (φ.toFun (Ψ (zface z))).im*
        CalderonN.coordDeriv 0 ((physicalComplexTrialComponent φ Complex.imCLM).toFun ∘ Ψ) (zface z))) := by
      dsimp only [read,E,physicalComplexTrialComponent,Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
      ring
    _ = _ := by
      rw [hp,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [faceEnergyCoefficient,E,G,y,zface]
      ring

end WeightedCalderon.GreenSource
