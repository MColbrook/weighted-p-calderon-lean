module
public import ActualConjugatedFullCoefficientRightInverse
public import ActualScaledSobolevL2ReadoutOperator
/-! Source-only actual conjugated inverse with a genuine bounded
local Hh Sobolev operator for EVERY forcing order. The SAME global
L2 R_h and its full distribution equation are retained. Actual local
regularity plus graph uniqueness constructs the bounded readout;
no solution/operator/regularity certificate is supplied.
Codex AI; accepted original right-inverse proof reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs WeightedCalderon.CompactTest WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_conjugated_scaled_Sobolev_right_inverse
    {n : ℕ} (Ω : TopologicalSpace.Opens (Space (n+2))) (V : Set (Space (n+2)))
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
    (hBounded : Bornology.IsBounded (Ω : Set (Space (n+2))))
    (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set (Space (n+2)))) :
    ∃ (W : UniformEllipticFamily (n+2)) (Kc C0 : ℝ)
      (R : ℝ→(LocalL2 Ω →L[ℝ] LocalL2 Ω)),
      1 ≤ Kc ∧ 0<C0 ∧ W.radius<C.radius ∧
      C0=2*modelH2EstimateConstant (n+2) p (modelEllipticityLower p)
        (modelEllipticityUpper p) ∧
      (∀ h : ℝ,∀ hh : 0<h,∀ hh0 : h ≤ W.radius,
        let s : SmallParameter W.radius := ⟨h,hh,hh0⟩
        ‖R h‖ ≤ C0/(h*Real.sqrt Kc) ∧
        (∀ hs : |h|<C.radius,∀ phi : SmoothTest Ω,∀ y∈Ω,
          actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hs phi y=
            familyTestOperator W s phi y) ∧
        ∀ (f : LocalL2 Ω) (phi : SmoothTest Ω),
          (∫ y,R h f y*
            (exponentialConjugation (quadraticPhase Kc (0 : Fin (n+2)))
              (quadraticPhase_contDiff Kc 0) (familyTestAdjoint W s) phi) y
              ∂volume.restrict (Ω : Set (Space (n+2))))=
            ∫ y,f y*phi y ∂volume.restrict (Ω : Set (Space (n+2)))) ∧
      ∀ k : ℕ,∃ Cs : ℝ,0<Cs ∧
        ∀ h : ℝ,∀ hh : 0<h,h ≤ W.radius →
        letI : Fact (0<h) := ⟨hh⟩
        ∃ Q : ActualLocalScaledSobolev (m:=k) (Ω : Set (Space (n+2))) h →L[ℝ]
          ActualLocalScaledSobolev (m:=k+2) V h,
          ‖Q‖ ≤ Cs/h ∧
          ∀ F : ActualLocalScaledSobolev (m:=k) (Ω : Set (Space (n+2))) h,
            wkpBaseCoordinateCLM (show WkpSpaceOn (n+2) (k+2) 2 V from Q F)=
              restrictDerivLp (fun x hx => hVΩ (subset_closure hx))
                (R h (wkpBaseCoordinateCLM
                  (show WkpSpaceOn (n+2) k 2 (Ω : Set (Space (n+2))) from F))) := by
  obtain ⟨W,Kc,C0,R,hKc,hC0,hWR,hCeq,hData,hRead⟩ :=
    exists_actual_conjugated_full_coefficient_right_inverse
      (Ω:=Ω) (V:=V) p hp ell theta C v hv hvp M c hc hBounded hV hVc hVΩ
  refine ⟨W,Kc,C0,R,hKc,hC0,hWR,hCeq,hData,?_⟩
  intro k
  obtain ⟨Cs,hCs,hRegular⟩ := hRead k
  refine ⟨Cs,hCs,?_⟩
  intro h hh hhr
  letI : Fact (0<h) := ⟨hh⟩
  let i : V ⊆ (Ω : Set (Space (n+2))) := fun x hx => hVΩ (subset_closure hx)
  let R0 := (restrictDerivLp i).comp (R h)
  have hReg : ∀ F : WkpSpaceOn (n+2) k 2 (Ω : Set (Space (n+2))),
      ∃ U : WkpSpaceOn (n+2) (k+2) 2 V,
        wkpBaseCoordinateCLM U=R0 (wkpBaseCoordinateCLM F) ∧
        localScaledHilbertNorm h U ≤ (Cs/h)*localScaledHilbertNorm h F := by
    intro F
    obtain ⟨U,hU,hNorm⟩ := hRegular h hh hhr F
    refine ⟨U,?_,hNorm⟩
    apply Lp.ext
    exact hU.trans (restrictDerivLp_apply_ae i (R h (wkpBaseCoordinateCLM F))).symm
  exact exists_actual_scaled_Sobolev_operator_of_L2_readings
    (Ω : Set (Space (n+2))) V hV h R0 (Cs/h) (div_nonneg hCs.le hh.le) hReg

end WeightedCalderon.Profile
end
