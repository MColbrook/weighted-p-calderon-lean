module
public import CoordinateFaceCoefficientLocalization

/-! Pure coordinate metric recovery from the literal face coefficient
integrals. This adapts the attributed actual principal-density and
normal-jet recursion of RapidBoundaryMetric/RapidBoundaryJets, removing
EVERY manifold/DirichletData/native-wave premise. The physical source
construction proves the displayed integral premise separately. No metric
value or matched-jet certificate is assumed. Codex AI;
OpenAICalderon606ebcb3305a1780744151f8455e6ab81243e8fc BSD-3-Clause
and actual Taylor/symbol algebra attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundaryRapid
open Filter Finset MeasureTheory Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
def CoordinateFaceIntegralAgreement
    {O₁ O₂ : Set (X (m+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g₁ g₂ : MetricField (m+1)) (hg₁ : SmoothMetric O₁ g₁) (hg₂ : SmoothMetric O₂ g₂)
    {U : Set (X m)} (hF₁ : MapsTo normalFacePoint U O₁) (hF₂ : MapsTo normalFacePoint U O₂)
    (l r : Fin (m+1) → ℝ) (V : Set (X m)) : Prop :=
    ∀ (ξ : Fin m → ℝ) (hξ : ξ≠0),
    let B₁ := boundaryLayerCoefficientsOfMetric hO₁ g₁ hg₁
      (fun y hy => by simpa only [signedLayerCoordinates_face] using hF₁ hy) ξ hξ
    let B₂ := boundaryLayerCoefficientsOfMetric hO₂ g₂ hg₂
      (fun y hy => by simpa only [signedLayerCoordinates_face] using hF₂ hy) ξ hξ
    ∀ (k : ℕ) (a : X m → ℝ),ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a⊆V →
      (∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
        faceEnergyCoefficient g₁ B₁ (fun z => (a z : ℂ)) k (WithLp.toLp 2 y))=
      ∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
        faceEnergyCoefficient g₂ B₂ (fun z => (a z : ℂ)) k (WithLp.toLp 2 y)
theorem coordinate_metric_eqOn_face_of_coefficient_integrals
    (hn : 2 ≤ m)
    {O₁ O₂ : Set (X (m+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g₁ g₂ : MetricField (m+1)) (hg₁ : SmoothMetric O₁ g₁) (hg₂ : SmoothMetric O₂ g₂)
    (hN₁ : HasNormalMetricBlock 0 g₁ O₁) (hN₂ : HasNormalMetricBlock 0 g₂ O₂)
    {U V : Set (X m)} (hU : IsOpen U) (hV : IsOpen V)
    (hF₁ : MapsTo normalFacePoint U O₁) (hF₂ : MapsTo normalFacePoint U O₂)
    {l r : Fin (m+1) → ℝ}
    (hQU : MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U)
    (hVS : V⊆WithLp.ofLp ⁻¹' Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0))
    (hIntegral : CoordinateFaceIntegralAgreement hO₁ hO₂ g₁ g₂ hg₁ hg₂ hF₁ hF₂ l r V) :    EqOn (g₁ ∘ normalFacePoint) (g₂ ∘ normalFacePoint) V := by
  have hVU : V⊆U := fun y hy => by
    simpa only [WithLp.toLp_ofLp] using hQU (hVS hy)
  have hLead (ξ : I m → ℝ) (hξ : ξ ≠ 0) :
      EqOn (fun y => boundaryPrincipalDensitySymbol (tangentialMetricBlock (g₁ (normalFacePoint y)))
        (WithLp.toLp 2 ξ))
        (fun y => boundaryPrincipalDensitySymbol (tangentialMetricBlock (g₂ (normalFacePoint y)))
        (WithLp.toLp 2 ξ)) V := by
    let B₁ := boundaryLayerCoefficientsOfMetric hO₁ g₁ hg₁
      (fun y hy => by simpa only [signedLayerCoordinates_face] using hF₁ hy) ξ hξ
    let B₂ := boundaryLayerCoefficientsOfMetric hO₂ g₂ hg₂
      (fun y hy => by simpa only [signedLayerCoordinates_face] using hF₂ hy) ξ hξ
    let C₁ (y : X m) := chartVolume g₁ (normalFacePoint y) * B₁.kappa y
    let C₂ (y : X m) := chartVolume g₂ (normalFacePoint y) * B₂.kappa y
    have hC₁ : ContinuousOn C₁ U :=
      ((CalderonN.contDiffOn_metric_volume hg₁).continuousOn.comp
        continuous_normalFacePoint.continuousOn hF₁).mul B₁.kappa_smooth.continuousOn
    have hC₂ : ContinuousOn C₂ U :=
      ((CalderonN.contDiffOn_metric_volume hg₂).continuousOn.comp
        continuous_normalFacePoint.continuousOn hF₂).mul B₂.kappa_smooth.continuousOn
    have hc := eqOn_coordinate_face_coefficient_difference_zero hO₁ hO₂ g₁ g₂ hg₁ hg₂ hU hV hF₁ hF₂ hQU hVS ξ hξ 0
      ((hC₁.sub hC₂).mono hVU) (hIntegral ξ hξ 0) (by
        dsimp only
        intro a ha hac hs y hy
        simp only [faceEnergyCoefficient_zero,C₁,C₂,B₁,B₂,Pi.sub_apply,mul_sub])
    intro y hy
    have hC : C₁ y = C₂ y := sub_eq_zero.mp (hc hy)
    exact (facePrincipal_eq_principalDensitySymbol hO₁ hg₁ hN₁
      hF₁ ξ hξ (hVU hy)).symm.trans (hC.trans
        (facePrincipal_eq_principalDensitySymbol hO₂ hg₂ hN₂
          hF₂ ξ hξ (hVU hy)))
  intro y hy
  have hp₁ := hg₁.2 _ (hF₁ (hVU hy))
  have hp₂ := hg₂.2 _ (hF₂ (hVU hy))
  apply normalMetric_eq_of_tangentialMetricBlock_eq hp₁.isHermitian.isSymm hp₂.isHermitian.isSymm
    (hN₁ _ (hF₁ (hVU hy))) (hN₂ _ (hF₂ (hVU hy)))
  apply boundaryMetric_eq_of_principalDensitySymbol_eq hn
    (tangentialMetricBlock_posDef hp₁) (tangentialMetricBlock_posDef hp₂)
  intro ξ
  by_cases hξ : ξ = 0
  · simp [hξ,boundaryPrincipalDensitySymbol,metricPair]
  have hξ' : (WithLp.ofLp ξ : I m → ℝ) ≠ 0 := by
    intro h
    apply hξ
    apply WithLp.ofLp_injective
    exact h
  simpa only [WithLp.toLp_ofLp,Function.comp_apply] using hLead _ hξ' hy

end WeightedCalderon.BoundaryRapid
