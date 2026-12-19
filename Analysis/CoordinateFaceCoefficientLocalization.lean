module
public import Proof.CalderonPatch.MeasuredBoundaryMetric
public import Proof.CalderonPatch.BoundarySquareTests

/-! Pure coordinate localization of actual face-coefficient integrals.
This adapts the attributed squared-test/volume-preserving coordinate proof
of RapidPointwiseBoundary, removing EVERY manifold/DirichletData/native
wave premise. The only measurement input is the literal coefficient-
integral equality proved by the actual physical source construction.
Continuity, integrability and conversion from Pi to Euclidean volume are
proved. It concludes scalar coefficient equality on the measured OPEN
patch; no metric equality is assumed. Codex AI,
retaining OpenAICalderon606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause and existing Mathlib square-test attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundaryRapid
open Filter Finset MeasureTheory Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem eqOn_coordinate_face_coefficient_difference_zero
    {O₁ O₂ : Set (X (m+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric O₁ g₁) (hg₂ : SmoothMetric O₂ g₂)
    {U V : Set (X m)} (hU : IsOpen U) (hV : IsOpen V)
    (hFace₁ : MapsTo normalFacePoint U O₁) (hFace₂ : MapsTo normalFacePoint U O₂)
    {l r : Fin (m+1) → ℝ}
    (hQU : MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U)
    (hVS : V⊆WithLp.ofLp ⁻¹' Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0))
    (ξ : Fin m → ℝ) (hξ : ξ≠0) (k : ℕ)
    {c : X m → ℝ} (hc : ContinuousOn c V)
    (hIntegral :
      let B₁ := boundaryLayerCoefficientsOfMetric hO₁ g₁ hg₁
        (fun y hy => by simpa only [signedLayerCoordinates_face] using hFace₁ hy) ξ hξ
      let B₂ := boundaryLayerCoefficientsOfMetric hO₂ g₂ hg₂
        (fun y hy => by simpa only [signedLayerCoordinates_face] using hFace₂ hy) ξ hξ
      ∀ a : X m → ℝ,ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a⊆V →
        (∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
          faceEnergyCoefficient g₁ B₁ (fun z => (a z : ℂ)) k (WithLp.toLp 2 y))=
        ∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
          faceEnergyCoefficient g₂ B₂ (fun z => (a z : ℂ)) k (WithLp.toLp 2 y))
    (hDiff :
      let B₁ := boundaryLayerCoefficientsOfMetric hO₁ g₁ hg₁
        (fun y hy => by simpa only [signedLayerCoordinates_face] using hFace₁ hy) ξ hξ
      let B₂ := boundaryLayerCoefficientsOfMetric hO₂ g₂ hg₂
        (fun y hy => by simpa only [signedLayerCoordinates_face] using hFace₂ hy) ξ hξ
      ∀ a : X m → ℝ,ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a⊆V →
        ∀ y∈V,faceEnergyCoefficient g₁ B₁ (fun z => (a z : ℂ)) k y-
          faceEnergyCoefficient g₂ B₂ (fun z => (a z : ℂ)) k y=a y^2*c y) :
    EqOn c 0 V := by
  let B₁ := boundaryLayerCoefficientsOfMetric hO₁ g₁ hg₁
    (fun y hy => by simpa only [signedLayerCoordinates_face] using hFace₁ hy) ξ hξ
  let B₂ := boundaryLayerCoefficientsOfMetric hO₂ g₂ hg₂
    (fun y hy => by simpa only [signedLayerCoordinates_face] using hFace₂ hy) ξ hξ
  let Q := Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)
  let S : Set (X m) := WithLp.ofLp ⁻¹' Q
  have hSU : S⊆U := fun y hy => by simpa only [WithLp.toLp_ofLp] using hQU hy
  apply eqOn_of_squared_test_pairings hV hVS hc continuousOn_const
  intro a ha hac has
  let b (y : X m) : ℂ := a y
  have hb : ContDiffOn ℝ ∞ b U := (Complex.ofRealCLM.contDiff.comp ha).contDiffOn
  let K := tsupport a
  have hK : IsCompact K := hac
  have hKU : K⊆U := has.trans (hVS.trans hSU)
  have hb0 : ∀ y∉K,b y=0 := fun y hy => by simp [b,image_eq_zero_of_notMem_tsupport hy]
  let P₁ (y : X m) := faceEnergyCoefficient g₁ B₁ b k y
  let P₂ (y : X m) := faceEnergyCoefficient g₂ B₂ b k y
  have hI₁ : IntegrableOn (fun z : Fin m → ℝ => P₁ (WithLp.toLp 2 z)) Q volume :=
    ((continuousOn_faceEnergyCoefficient hU hg₁ hFace₁ B₁ hK.isClosed b hb hb0 k).comp
      (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).continuousOn hQU).integrableOn_compact isCompact_Icc
  have hI₂ : IntegrableOn (fun z : Fin m → ℝ => P₂ (WithLp.toLp 2 z)) Q volume :=
    ((continuousOn_faceEnergyCoefficient hU hg₂ hFace₂ B₂ hK.isClosed b hb hb0 k).comp
      (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).continuousOn hQU).integrableOn_compact isCompact_Icc
  have hIeq : ∫ z in Q,P₁ (WithLp.toLp 2 z)-P₂ (WithLp.toLp 2 z)=0 := by
    rw [integral_sub hI₁ hI₂,hIntegral a ha hac has,sub_self]
  have hPoint (y : X m) : a y^2*c y=P₁ y-P₂ y := by
    by_cases hy : y∈V
    · exact (hDiff a ha hac has y hy).symm
    · have hyK : y∉K := fun h => hy (has h)
      have h := image_eq_zero_of_notMem_tsupport hyK
      simp [P₁,P₂,faceEnergyCoefficient,hb0 y hyK,h]
  have hTransform (f : X m → ℝ) :
      (∫ z in Q,f (WithLp.toLp 2 z))=∫ y in S,f y := by
    let L := MeasurableEquiv.toLp 2 (Fin m → ℝ)
    have hPre : L ⁻¹' S=Q := by ext z;simp [S,Q,L]
    rw [←hPre]
    exact (PiLp.volume_preserving_toLp (Fin m)).setIntegral_preimage_emb L.measurableEmbedding f S
  change (∫ x in S,a x^2*c x)=∫ x in S,a x^2*(0 : ℝ)
  simp only [mul_zero,integral_zero]
  rw [←hTransform (fun y => a y^2*c y),←hIeq]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => hPoint _)

end WeightedCalderon.BoundaryRapid
