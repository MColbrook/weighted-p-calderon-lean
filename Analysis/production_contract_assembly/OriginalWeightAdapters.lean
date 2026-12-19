module
public import FullPaperLocalFiniteApproximation
public import FullPaperConjugatedRightInverse
public import FullPaperPositiveWeightLogParameter
/-! New staging adapters; original positive weights on the SAME actual room.
Codex AI, reusing Root's checked local and log proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
theorem finite_approximation_positive_weight :
∀ {n : ℕ} (p : ℝ) (hp : 1 < p)
    (U : Set (Space (n+2))) (hU : IsOpen U)
    (gamma : Space (n+2) → ℝ) (hgamma : ContDiffOn ℝ ∞ gamma U)
    (hpos : ∀ x∈U,0<gamma x)
    (K : Set (Space (n+2))) (hK : IsCompact K) (hKU : K⊆U) (M : ℕ),
 let logWeight := fun x => Real.log (gamma x)
 EqOn (fun x => Real.exp (logWeight x)) gamma U ∧
 (∃ (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (ε : ℝ),
      0 < ε ∧ 0 < profileCutoffRadius p ∧
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      let W := finiteProfileFamily p d.corrector M
      (∀ h : ℝ, 0 < h → h < ε → ∀ x ∈ K,
        profileCutoffRadius p <
          ‖physicalNormalizedGradient h 0 1 (amplitudeFamilyAt ell h)
            (amplitudeFamilyAt theta h) (profileFamilyAt W h) x‖) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < ε →
        (∀ k ≤ r, ∀ is : Fin k → Fin (n+2), ∀ x ∈ K,
          |h ^ k * coordinateWord (List.ofFn is)
            (physicalNormalizedResidual p h 0 1 logWeight (amplitudeFamilyAt ell h)
              (amplitudeFamilyAt theta h) (profileFamilyAt W h)) x|
                ≤ C * h ^ (M+1)) ∧
        scaledCoordinateLInftyCNorm h r K
          (physicalNormalizedResidual p h 0 1 logWeight (amplitudeFamilyAt ell h)
            (amplitudeFamilyAt theta h) (profileFamilyAt W h))
              ≤ ENNReal.ofReal (C * h ^ (M+1))) := by
  intro n p hp U hU gamma hgamma hpos K hK hKU M
  dsimp only
  obtain ⟨hc,heq⟩ := smooth_positive_weight_log_parameter U gamma hgamma hpos
  exact ⟨heq,finite_approximation_local p hp U hU
    (fun x => Real.log (gamma x)) hc K hK hKU M⟩
theorem conjugated_right_inverse_positive_weight :
∀ {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n+2))} {V : Set (Space (n+2))}
    (p : ℝ) (hp : 1<p) (d : SmoothProfileCoefficients (n+2) (profilePeriod p))
    (M : ℕ) (gamma : Space (n+2) → ℝ)
    (B : Set (Space (n+2))) (hB : IsOpen B) (hgamma : ContDiffOn ℝ ∞ gamma B) (hpos : ∀ x∈B,0<gamma x)
    (hAvg : MapsTo (averagedInverseCoordinates p)
      (closure (Ω : Set (Space (n+2)))) B)
    (hΩ : Bornology.IsBounded (Ω : Set (Space (n+2))))
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V⊆Ω),
 let c := fun x => Real.log (gamma x)
 EqOn (fun x => Real.exp (c x)) gamma B ∧
 (∃ (q : ℝ → SecondOrderCoefficients (n+2)) (Kc h0 C0 : ℝ)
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
            hkScaledNorm h U≤Cs/h*hkScaledNorm h F) := by
  intro n Ω V p hp d M gamma B hB hgamma hpos hAvg hΩ hV hVc hVΩ
  dsimp only
  obtain ⟨hc,heq⟩ := smooth_positive_weight_log_parameter B gamma hgamma hpos
  exact ⟨heq,conjugated_right_inverse p hp d M
    (fun x => Real.log (gamma x)) B hB hc hAvg hΩ hV hVc hVΩ⟩
end PalomarPaper
end
