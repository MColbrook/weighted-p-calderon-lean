module
public import CoordinateMeasuredBoundaryMetric
public import Proof.CalderonPatch.NormalJetTraceDetermination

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
theorem coordinate_normalMetricJets_eqOn_of_coefficient_integrals
    (hn : 2 ≤ m)
    {O₁ O₂ : Set (X (m+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g₁ g₂ : MetricField (m+1)) (hg₁ : SmoothMetric O₁ g₁) (hg₂ : SmoothMetric O₂ g₂)
    (hN₁ : HasNormalMetricBlock 0 g₁ O₁) (hN₂ : HasNormalMetricBlock 0 g₂ O₂)
    {U V : Set (X m)} (hU : IsOpen U) (hV : IsOpen V)
    (hF₁ : MapsTo normalFacePoint U O₁) (hF₂ : MapsTo normalFacePoint U O₂)
    {l r : Fin (m+1) → ℝ}
    (hQU : MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U)
    (hVS : V⊆WithLp.ofLp ⁻¹' Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0))
    (hIntegral : CoordinateFaceIntegralAgreement hO₁ hO₂ g₁ g₂ hg₁ hg₂ hF₁ hF₂ l r V) :    ∀ k : ℕ,∀ i j : Fin (m+1),
      EqOn (normalJetAt (fun z => g₁ z i j) k) (normalJetAt (fun z => g₂ z i j) k) V := by
  have hVU : V⊆U := fun y hy => by
    simpa only [WithLp.toLp_ofLp] using hQU (hVS hy)
  have hG : EqOn (g₁ ∘ normalFacePoint) (g₂ ∘ normalFacePoint) V :=
    coordinate_metric_eqOn_face_of_coefficient_integrals hn hO₁ hO₂ g₁ g₂ hg₁ hg₂ hN₁ hN₂
      hU hV hF₁ hF₂ hQU hVS hIntegral
  have hStep (L : ℕ)
      (hJ : ∀ j ≤ L, EqOn (inverseNormalJet g₁ j) (inverseNormalJet g₂ j) V) :
      EqOn (inverseNormalJet g₁ (L+1)) (inverseNormalJet g₂ (L+1)) V := by
    let T (y : X m) := (g₁ (normalFacePoint y) *
      (inverseNormalJet g₁ (L+1) y - inverseNormalJet g₂ (L+1) y)).trace
    have hT : ContinuousOn T V := by
      have h₁ := contDiffOn_normalJetAt hO₁
        ((contDiffOn_const (c := (-2 : ℝ))).mul (contDiffOn_laplaceFirstCoeff hO₁ hg₁ 0)) hF₁ L
      have h₂ := contDiffOn_normalJetAt hO₂
        ((contDiffOn_const (c := (-2 : ℝ))).mul (contDiffOn_laplaceFirstCoeff hO₂ hg₂ 0)) hF₂ L
      refine ((h₁.sub h₂).continuousOn.mono hVU).congr ?_
      intro y hy
      exact (signed_normalDrift_top_difference hO₁ hO₂
        hg₁ hg₂ hN₁ hN₂
        (hF₁ (hVU hy)) (hF₂ (hVU hy)) L (fun j hj => hJ j hj hy)).symm
    have hRead (ξ : I m → ℝ) (hξ : ξ ≠ 0) : ∀ y ∈ V,
        inverseQuadraticNormalJet g₁ (L+1) ξ y - inverseQuadraticNormalJet g₂ (L+1) ξ y =
          faceInverseQuadratic g₁ ξ y * T y := by
      let B₁ := boundaryLayerCoefficientsOfMetric hO₁ g₁ hg₁
        (fun y hy => by simpa only [signedLayerCoordinates_face] using hF₁ hy) ξ hξ
      let B₂ := boundaryLayerCoefficientsOfMetric hO₂ g₂ hg₂
        (fun y hy => by simpa only [signedLayerCoordinates_face] using hF₂ hy) ξ hξ
      let Q (y : X m) := inverseQuadraticNormalJet g₁ (L+1) ξ y - inverseQuadraticNormalJet g₂ (L+1) ξ y
      let F (y : X m) := (Q y - B₁.kappa y ^ 2 * T y) / (2 * B₁.kappa y) ^ (L+2)
      let C (y : X m) := chartVolume g₁ (normalFacePoint y) * F y
      have hQ : ContinuousOn Q V := ((contDiffOn_inverseQuadraticNormalJet hO₁
        hg₁ hF₁ (L+1) ξ).sub (contDiffOn_inverseQuadraticNormalJet hO₂
          hg₂ hF₂ (L+1) ξ)).continuousOn.mono hVU
      have hκ : ContinuousOn B₁.kappa V := B₁.kappa_smooth.continuousOn.mono hVU
      have hκp (y : X m) (hy : y ∈ V) : 0 < B₁.kappa y := B₁.kappa_pos y (hVU hy)
      have hVolume : ContinuousOn (fun y => chartVolume g₁ (normalFacePoint y)) V :=
        ((CalderonN.contDiffOn_metric_volume hg₁).continuousOn.comp
          continuous_normalFacePoint.continuousOn hF₁).mono hVU
      have hC : ContinuousOn C V := hVolume.mul
        ((hQ.sub ((hκ.pow 2).mul hT)).div (((continuousOn_const (c := (2 : ℝ))).mul hκ).pow (L+2))
          (fun y hy => pow_ne_zero _ (mul_ne_zero two_ne_zero (hκp y hy).ne')))
      have hMeasured := eqOn_coordinate_face_coefficient_difference_zero hO₁ hO₂ g₁ g₂ hg₁ hg₂ hU hV hF₁ hF₂ hQU hVS ξ hξ (L+1) hC (hIntegral ξ hξ (L+1)) (by
          dsimp only
          intro a ha hac has y hy
          let b (z : X m) : ℂ := a z
          have hb : ContDiffOn ℝ ∞ b U := (Complex.ofRealCLM.contDiff.comp ha).contDiffOn
          have hb0 (z : X m) (hz : z ∉ tsupport a) : b z = 0 := by
            simp [b,image_eq_zero_of_notMem_tsupport hz]
          have hTop := traceCoefficient_metric_top_difference hO₁ hO₂
            hg₁ hg₂ hN₁ hN₂ hU hV hVU hF₁ hF₂ ξ hξ
            hac.isClosed b hb hb0 L hJ hy
          have hTop' : B₁.traceCoefficient b (L+1) y - B₂.traceCoefficient b (L+1) y =
              b y * ((-F y : ℝ) : ℂ) := by
            change _ = _ at hTop
            simpa only [F,neg_div] using hTop
          have hρ : chartVolume g₂ (normalFacePoint y) = chartVolume g₁ (normalFacePoint y) :=
            congrArg (fun A : Mat (m+1) => Real.sqrt A.det) (hG hy).symm
          change faceEnergyCoefficient g₁ B₁ b (L+1) y -
            faceEnergyCoefficient g₂ B₂ b (L+1) y = _
          rw [faceEnergyCoefficient,faceEnergyCoefficient,hρ]
          have hCombine :
              -(chartVolume g₁ (normalFacePoint y) * ((starRingEnd ℂ) (b y) *
                B₁.traceCoefficient b (L+1) y).re) -
              -(chartVolume g₁ (normalFacePoint y) * ((starRingEnd ℂ) (b y) *
                B₂.traceCoefficient b (L+1) y).re) =
              -(chartVolume g₁ (normalFacePoint y) * ((starRingEnd ℂ) (b y) *
                (B₁.traceCoefficient b (L+1) y - B₂.traceCoefficient b (L+1) y)).re) := by
            rw [mul_sub,Complex.sub_re]
            ring
          rw [hCombine,hTop']
          simp only [b,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
            Complex.conj_re,Complex.conj_im,zero_mul,mul_zero,sub_zero,add_zero,neg_zero,C]
          ring)
      intro y hy
      have hPos : chartVolume g₁ (normalFacePoint y) ≠ 0 :=
        (Real.sqrt_pos.2 (hg₁.2 _ (hF₁ (hVU hy))).det_pos).ne'
      have hF₀ : F y = 0 := (mul_eq_zero.mp (hMeasured hy)).resolve_left hPos
      have hDen : (2 * B₁.kappa y) ^ (L+2) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero two_ne_zero (hκp y hy).ne')
      have hE : Q y - B₁.kappa y ^ 2 * T y = 0 :=
        ((div_eq_iff hDen).mp hF₀).trans (zero_mul _)
      have hkSq : B₁.kappa y ^ 2 = faceInverseQuadratic g₁ ξ y :=
        Real.sq_sqrt (faceInverseQuadratic_pos hg₁ ξ hξ (by
          simpa only [signedLayerCoordinates_face] using hF₁ (hVU hy))).le
      rw [hkSq] at hE
      exact sub_eq_zero.mp hE
    intro y hy
    apply inverseNormalJet_eq_of_trace_direction hn hO₁ hO₂
      hg₁ hg₂ hN₁ hN₂ (hF₁ (hVU hy)) (hF₂ (hVU hy))
    intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ,inverseQuadraticNormalJet,faceInverseQuadratic]
    · exact hRead ξ hξ y hy
  have hAll (k : ℕ) : EqOn (inverseNormalJet g₁ k) (inverseNormalJet g₂ k) V := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        intro y hy
        rw [inverseNormalJet_zero,inverseNormalJet_zero]
        exact congrArg (fun A : Mat (m+1) => A⁻¹) (hG hy)
      | succ L => exact hStep L (fun j hj => ih j (Nat.lt_succ_iff.mpr hj))
  intro k i j y hy
  exact normalJetAt_metric_entry_eq_of_inverseNormalJet_eq hO₁ hO₂
    hg₁ hg₂ (hF₁ (hVU hy)) (hF₂ (hVU hy)) k (fun l _ => hAll l hy) i j

end WeightedCalderon.BoundaryRapid
