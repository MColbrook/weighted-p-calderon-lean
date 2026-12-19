module
public import FullPaperConjugatedRightInverseGlobal
public import FullPaperCoordinateDomainSourceBridge
public import FullPaperRightInverseCoefficientLocality
/-! Proposition 3.3 with the literal LOCAL coefficient box. The averaged-domain
margin constructs a compact extension room, and true inverse containment and
derivative locality identify the original local linearization. The SAME q/R
witnesses retain every distributional and full rough Sobolev conclusion.
Codex AI; attributed native inverse and coordinate constructions reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem conjugated_right_inverse
    {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n+2))} {V : Set (Space (n+2))}
    (p : ℝ) (hp : 1<p) (d : SmoothProfileCoefficients (n+2) (profilePeriod p))
    (M : ℕ) (c : Space (n+2) → ℝ)
    (B : Set (Space (n+2))) (hB : IsOpen B) (hc : ContDiffOn ℝ ∞ c B)
    (hAvg : MapsTo (averagedInverseCoordinates p)
      (closure (Ω : Set (Space (n+2)))) B)
    (hΩ : Bornology.IsBounded (Ω : Set (Space (n+2))))
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V⊆Ω) :
    ∃ (q : ℝ → SecondOrderCoefficients (n+2)) (Kc h0 C0 : ℝ)
      (R : ℝ → LocalL2 Ω →L[ℝ] LocalL2 Ω),
      1≤Kc ∧ 0<h0 ∧ h0≤1 ∧ 0<C0 ∧
      (∀ h : ℝ,0<h → h≤h0 →
        MapsTo (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
          (finiteAmplitudeFamily d.theta M)) (closure (Ω : Set (Space (n+2)))) B ∧
        IsCompact (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
          (finiteAmplitudeFamily d.theta M) '' closure (Ω : Set (Space (n+2)))) ∧
        ‖R h‖≤C0/(h*Real.sqrt Kc) ∧
        (∀ f : LocalL2 Ω,‖R h f‖≤C0/(h*Real.sqrt Kc)*‖f‖) ∧
        (∀ φ : SmoothTest Ω,∀ y∈Ω,
          transformedLinearizedOperator p d M c h (φ : Space (n+2) → ℝ) y=
            secondOrderApply h (q h) (φ : Space (n+2) → ℝ) y) ∧
        ∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
          (∫ y in (Ω : Set (Space (n+2))),
            (R h f : Space (n+2) → ℝ) y*
              conjugatedSecondOrderAdjoint Kc h (q h) (φ : Space (n+2) → ℝ) y)=
            ∫ y in (Ω : Set (Space (n+2))),(f : Space (n+2) → ℝ) y*φ y) ∧
      ∀ k : ℕ,∃ Cs : ℝ,0<Cs ∧ ∀ h : ℝ,0<h → h≤h0 →
        ∀ F : Hk (n+2) k (Ω : Set (Space (n+2))),
          ∃ U : Hk (n+2) (k+2) V,
            hkBase U=ᵐ[volume.restrict V]
              (R h (hkCoordinate F (jetBaseIndex (n+2) k)) : Space (n+2) → ℝ) ∧
            hkScaledNorm h U≤Cs/h*hkScaledNorm h F := by
  let A := closure (Ω : Set (Space (n+2)))
  have hA : IsCompact A :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ.closure
  have hAv : Continuous (averagedInverseCoordinates p : Space (n+2) → Space (n+2)) := by
    rw [averagedInverseCoordinates_eq_native]
    exact (WeightedCalderon.Profile.euclideanAverageInverseCLM n p).continuous
  let Ka := averagedInverseCoordinates p '' A
  have hKa : IsCompact Ka := hA.image hAv
  have hKaB : Ka⊆B := by
    rintro _ ⟨y,hy,rfl⟩
    exact hAvg hy
  obtain ⟨N,hN,hKaN,hNB,c0,hc0,_hc0c,_hc0s,hEq⟩ :=
    WeightedCalderon.InterfaceGluing.exists_compact_smooth_scalar_extension_of_local_germs
      Ka B univ hKa hB hKaB c
      (fun x hx => ⟨B,hB,hKaB hx,c,hc,fun _ _ => rfl⟩)
  have hcEq : EqOn c0 c N := by simpa only [univ_inter] using hEq
  have hAvgN : MapsTo (averagedInverseCoordinates p) A N := by
    intro y hy
    exact hKaN ⟨y,hy,rfl⟩
  obtain ⟨εm,hεm,hMaps⟩ := corrected_coordinates_fixed_domains p hp d M
    ∅ A univ N isCompact_empty hA isOpen_univ hN
    (by intro _ hx; exact False.elim hx) hAvgN
  obtain ⟨εc,hεc,hCont⟩ := corrected_coordinates_inverse_continuous_small p hp d M
  obtain ⟨q,Kc,h1,C0,R,hKc,hh1,hh1one,hC0,hData,hReg⟩ :=
    conjugated_right_inverse_global p hp d M c0 hc0 hΩ hV hVc hVΩ
  let h0 := min h1 (min (εm/2) (εc/2))
  have hh0 : 0<h0 := lt_min hh1 (lt_min (half_pos hεm) (half_pos hεc))
  have h01 : h0≤h1 := min_le_left _ _
  have h0m : h0≤εm/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h0c : h0≤εc/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨q,Kc,h0,C0,R,hKc,hh0,h01.trans hh1one,hC0,?_,?_⟩
  · intro h hh hh0
    have hm : h<εm := (hh0.trans h0m).trans_lt (half_lt_self hεm)
    have hc' : h<εc := (hh0.trans h0c).trans_lt (half_lt_self hεc)
    obtain ⟨_hF,_hFc,hInvN,hInvCompact⟩ := hMaps h hh hm
    obtain ⟨hNorm,hAction,hOp,hRight⟩ := hData h hh (hh0.trans h01)
    refine ⟨(fun y hy => hNB (hInvN hy)),hInvCompact,hNorm,hAction,?_,hRight⟩
    intro φ y hy
    have hOperatorEq := transformedLinearizedOperator_eqOn_logWeight
      p d M c0 c h (Ω : Set (Space (n+2))) N hN hcEq (hCont h hh hc')
      (fun z hz => hInvN (subset_closure hz)) (φ : Space (n+2) → ℝ)
    exact (hOperatorEq hy).symm.trans (hOp φ y hy)
  · intro k
    obtain ⟨Cs,hCs,hRegularity⟩ := hReg k
    exact ⟨Cs,hCs,fun h hh hh0 F => hRegularity h hh (hh0.trans h01) F⟩

end PalomarPaper
