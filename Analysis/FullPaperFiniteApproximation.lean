module
public import production_contract_full.ApproximationVocabulary
public import FullPaperCellSourceBridge
public import FiniteApproximationTheorem
/-! Complete finite approximation with the SAME polynomials and residual in all
derivative and scaled L-infinity bounds. Exact source identities and all-order
estimates reuse the attributed native proofs. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem wolffWave_deriv (p : ℝ) (hp : 1<p) (s : ℝ) :
    deriv (wolffWave p) s=wolffSlope p s := by
  rw [wolffWave_eq_native p hp,wolffSlope_eq_native p hp]
  exact WeightedCalderon.Profile.deriv_wave p hp s

def toNativeProfileCoefficients {n : ℕ} {T : ℝ} (d : SmoothProfileCoefficients n T) :
    WeightedCalderon.Profile.SmoothProfileCoefficients (Fin n) T :=
  ⟨d.ell,d.theta,d.corrector,d.ell_smooth,d.theta_smooth,d.corrector_smooth,
    d.ell_compact,d.theta_compact,d.corrector_compact,d.corrector_periodic⟩
def ofNativeProfileCoefficients {n : ℕ} {T : ℝ}
    (d : WeightedCalderon.Profile.SmoothProfileCoefficients (Fin n) T) :
    SmoothProfileCoefficients n T :=
  ⟨d.ell,d.theta,d.corrector,d.ell_smooth,d.theta_smooth,d.corrector_smooth,
    d.ell_compact,d.theta_compact,d.corrector_compact,d.corrector_periodic⟩

theorem toNative_ofNative_ProfileCoefficients {n : ℕ} {T : ℝ}
    (d : WeightedCalderon.Profile.SmoothProfileCoefficients (Fin n) T) :
    toNativeProfileCoefficients (ofNativeProfileCoefficients d)=d := by
  cases d
  rfl
theorem ofNative_toNative_ProfileCoefficients {n : ℕ} {T : ℝ}
    (d : SmoothProfileCoefficients n T) :
    ofNativeProfileCoefficients (toNativeProfileCoefficients d)=d := by
  cases d
  rfl

theorem finiteAmplitudeFamily_eq_native {n : ℕ} (f : ℕ → Space n → ℝ) (M : ℕ) :
    finiteAmplitudeFamily f M=WeightedCalderon.Profile.finiteAmplitudeFamily f M := rfl
theorem finiteProfileFamily_eq_native {n : ℕ} (p : ℝ) (hp : 1<p)
    (v : ℕ → Space n × ℝ → ℝ) (M : ℕ) :
    finiteProfileFamily p v M=WeightedCalderon.Profile.finiteProfileFamily p hp v M := by
  funext z
  simp only [finiteProfileFamily,WeightedCalderon.Profile.finiteProfileFamily,
    WeightedCalderon.Profile.leadingProfile,wolffWave_eq_native p hp]
theorem amplitudeFamilyAt_eq_native {n : ℕ} (ell : Space n × ℝ → ℝ) (h : ℝ) :
    amplitudeFamilyAt ell h=WeightedCalderon.Profile.amplitudeFamilyAt ell h := rfl
theorem profileFamilyAt_eq_native {n : ℕ} (W : (Space n × ℝ) × ℝ → ℝ) (h : ℝ) :
    profileFamilyAt W h=WeightedCalderon.Profile.profileFamilyAt W h := rfl
theorem approximationPhase_eq_native {n : ℕ} (h : ℝ) (b : Fin n) (theta : Space n → ℝ) :
    approximationPhase h b theta=WeightedCalderon.Profile.approximationPhase h b theta := by
  funext x
  simp only [approximationPhase,WeightedCalderon.Profile.approximationPhase,
    WeightedCalderon.Profile.waveCoordinate_apply]
theorem approximationExponent_eq_native {n : ℕ} (h : ℝ) (a : Fin n) (ell : Space n → ℝ) :
    approximationExponent h a ell=WeightedCalderon.Profile.approximationExponent h a ell := by
  funext x
  simp only [approximationExponent,WeightedCalderon.Profile.approximationExponent,
    WeightedCalderon.Profile.waveCoordinate_apply]
theorem approximationWave_eq_native {n : ℕ} (h : ℝ) (a b : Fin n) (ell theta : Space n → ℝ)
    (W : Space n × ℝ → ℝ) :
    approximationWave h a b ell theta W=
      WeightedCalderon.Profile.approximationWave h a b ell theta W := by
  funext x
  simp only [approximationWave,WeightedCalderon.Profile.approximationWave,
    approximationExponent_eq_native,approximationPhase_eq_native]
theorem physicalNormalizedGradient_eq_native {n : ℕ} (h : ℝ) (a b : Fin n)
    (ell theta : Space n → ℝ) (W : Space n × ℝ → ℝ) :
    physicalNormalizedGradient h a b ell theta W=
      WeightedCalderon.Profile.physicalNormalizedGradient h a b ell theta W := by
  funext x
  simp only [physicalNormalizedGradient,WeightedCalderon.Profile.physicalNormalizedGradient,
    approximationExponent_eq_native,approximationWave_eq_native]
theorem euclideanDivergence_eq_native {n : ℕ} (F : Space n → Space n) :
    euclideanDivergence F=WeightedCalderon.Profile.euclideanDivergence F := by
  funext x
  simp only [euclideanDivergence,WeightedCalderon.Profile.euclideanDivergence,
    coordinatePartial,EuclideanSpace.basisFun_apply]
theorem physicalNormalizedResidual_eq_native {n : ℕ} (p h : ℝ) (a b : Fin n)
    (logWeight ell theta : Space n → ℝ) (W : Space n × ℝ → ℝ) :
    physicalNormalizedResidual p h a b logWeight ell theta W=
      WeightedCalderon.Profile.physicalNormalizedResidual p h a b logWeight ell theta W := by
  funext x
  simp only [physicalNormalizedResidual,WeightedCalderon.Profile.physicalNormalizedResidual,
    approximationExponent_eq_native,approximationWave_eq_native,
    euclideanDivergence_eq_native,WeightedCalderon.flux]
theorem profileCutoffRadius_eq_native (p : ℝ) :
    profileCutoffRadius p=WeightedCalderon.Profile.profileCutoffRadius p := rfl

theorem coordinateWord_eq_native_slow {n : ℕ} (w : List (Fin n)) (f : Space n → ℝ) :
    coordinateWord w f=WeightedCalderon.Profile.iteratedCoordinateDerivative w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change coordinatePartial i (coordinateWord w f)=
      WeightedCalderon.Profile.coordinateDerivative i
        (WeightedCalderon.Profile.iteratedCoordinateDerivative w f)
    rw [ih,coordinatePartial_eq_native]
theorem scaledCoordinateLInftyCNorm_eq_native {n : ℕ} (h : ℝ) (r : ℕ)
    (K : Set (Space n)) (f : Space n → ℝ) :
    scaledCoordinateLInftyCNorm h r K f=
      WeightedCalderon.Profile.scaledCoordinateLInftyCNorm h r K f := by
  simp only [scaledCoordinateLInftyCNorm,WeightedCalderon.Profile.scaledCoordinateLInftyCNorm,
    coordinateWord_eq_native_slow]

theorem finite_approximation
    {n : ℕ} (p : ℝ) (hp : 1 < p)
    (logWeight : Space (n+2) → ℝ) (hlog : ContDiff ℝ ∞ logWeight)
    (K : Set (Space (n+2))) (hK : IsCompact K) (M : ℕ) :
    ∃ (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (ε : ℝ),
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
              ≤ ENNReal.ofReal (C * h ^ (M+1)) := by
  obtain ⟨d,ε,hε,hGradient,hDerivative⟩ :=
    WeightedCalderon.Profile.exists_finite_approximation_scaled_derivative_estimates
      p hp (0 : Fin (n+2)) 1 (by exact Fin.zero_ne_one) logWeight hlog K hK M
  refine ⟨ofNativeProfileCoefficients d,ε,hε,?_,?_⟩
  · exact WeightedCalderon.Profile.profileCutoffRadius_pos p
  dsimp only
  constructor
  · simpa only [ofNativeProfileCoefficients,profileCutoffRadius_eq_native,
      physicalNormalizedGradient_eq_native,amplitudeFamilyAt_eq_native,
      finiteAmplitudeFamily_eq_native,profileFamilyAt_eq_native,
      finiteProfileFamily_eq_native p hp] using hGradient
  · intro r
    obtain ⟨C,hC,hBound⟩ := hDerivative r
    refine ⟨C,hC,?_⟩
    intro h hh hs
    constructor
    · simpa only [ofNativeProfileCoefficients,coordinateWord_eq_native_slow,
        physicalNormalizedResidual_eq_native,amplitudeFamilyAt_eq_native,
        finiteAmplitudeFamily_eq_native,profileFamilyAt_eq_native,
        finiteProfileFamily_eq_native p hp] using hBound h hh hs
    · simpa only [ofNativeProfileCoefficients,scaledCoordinateLInftyCNorm_eq_native,
        physicalNormalizedResidual_eq_native,amplitudeFamilyAt_eq_native,
        finiteAmplitudeFamily_eq_native,profileFamilyAt_eq_native,
        finiteProfileFamily_eq_native p hp] using
        WeightedCalderon.Profile.scaledCoordinateLInftyCNorm_le h r K hK.measurableSet
          (WeightedCalderon.Profile.physicalNormalizedResidual p h 0 1 logWeight
            (WeightedCalderon.Profile.amplitudeFamilyAt
              (WeightedCalderon.Profile.finiteAmplitudeFamily d.ell M) h)
            (WeightedCalderon.Profile.amplitudeFamilyAt
              (WeightedCalderon.Profile.finiteAmplitudeFamily d.theta M) h)
            (WeightedCalderon.Profile.profileFamilyAt
              (WeightedCalderon.Profile.finiteProfileFamily p hp d.corrector M) h))
          (C*h^(M+1)) (mul_nonneg hC (pow_nonneg hh.le _)) (hBound h hh hs)

end PalomarPaper
