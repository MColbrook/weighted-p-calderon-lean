module
public import FullPaperRightInverseOperatorBridge
public import FullPaperRightInverseCoefficientBridge
public import FullPaperSobolevSourceBridge
/-! The full real right inverse, retaining the SAME explicit differential
coefficients, distributional equation and every rough Sobolev forcing graph.
The actual analytic construction is reused with its attribution. This global
coefficient auxiliary is localized separately to the paper's coordinate box.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem conjugated_right_inverse_global
    {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n+2))} {V : Set (Space (n+2))}
    (p : ℝ) (hp : 1<p) (d : SmoothProfileCoefficients (n+2) (profilePeriod p))
    (M : ℕ) (c : Space (n+2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hΩ : Bornology.IsBounded (Ω : Set (Space (n+2))))
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V⊆Ω) :
    ∃ (q : ℝ → SecondOrderCoefficients (n+2)) (Kc h0 C0 : ℝ)
      (R : ℝ → LocalL2 Ω →L[ℝ] LocalL2 Ω),
      1≤Kc ∧ 0<h0 ∧ h0≤1 ∧ 0<C0 ∧
      (∀ h : ℝ,0<h → h≤h0 →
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
  obtain ⟨C⟩ := WeightedCalderon.Profile.exists_finite_slowCoordinateControl
    (toNativeProfileCoefficients d) M (0 : Fin (n+2)) 1
  obtain ⟨W,Kc,C0,R,hKc,hC0,hWR,_hCeq,hData,hReg⟩ :=
    WeightedCalderon.Profile.exists_actual_conjugated_full_coefficient_right_inverse
      p hp (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M)
      C d.corrector d.corrector_smooth d.corrector_periodic M c hc hΩ hV hVc hVΩ
  refine ⟨nativeRightInverseCoefficients W,Kc,W.radius,C0,R,
    hKc,W.radius_pos,W.radius_le_one,hC0,?_,?_⟩
  · intro h hh hh0
    obtain ⟨hNorm,hOperator,hRight⟩ := hData h hh hh0
    have hs : |h|<C.radius := by
      rw [abs_of_pos hh]
      exact lt_of_le_of_lt hh0 hWR
    refine ⟨hNorm,?_,?_,?_⟩
    · intro f
      exact ((R h).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right hNorm (norm_nonneg f))
    · intro φ y hy
      rw [transformedLinearizedOperator_eq_native p hp d M C c h hh.ne' hs,
        nativeRightInverseCoefficients_eq W h hh hh0,
        secondOrderApply_eq_nativeFamily W ⟨h,hh,hh0⟩ φ y]
      exact hOperator hs φ y hy
    · intro f φ
      rw [nativeRightInverseCoefficients_eq W h hh hh0]
      simpa only [←conjugatedSecondOrderAdjoint_eq_nativeFamily W ⟨h,hh,hh0⟩ Kc φ] using hRight f φ
  · intro k
    obtain ⟨Cs,hCs,hRegularity⟩ := hReg k
    refine ⟨Cs,hCs,?_⟩
    intro h hh hh0 F
    obtain ⟨U,hU,hNorm⟩ := hRegularity h hh hh0 (toNativeHk F)
    refine ⟨ofNativeHk U,?_,?_⟩
    · have hBase : hkBase (ofNativeHk U)=SobolevSpace.GraphSpace.baseRepresentative U := rfl
      have hForce : hkCoordinate F (jetBaseIndex (n+2) k)=
          SobolevSpace.GraphSpace.wkpBaseCoordinateCLM (toNativeHk F) := rfl
      rw [hBase,hForce]
      exact hU
    · simpa only [hkScaledNorm_eq_native,toNative_ofNative_Hk] using hNorm

end PalomarPaper
