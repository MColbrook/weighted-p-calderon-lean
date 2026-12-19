module
public import production_contract_full.CoordinateDomainVocabulary
public import FullPaperRightInverseOperatorBridge
public import CoordinateDomains
/-! Actual averaged-map domain margins and genuine inverse continuity from
the finite compact coefficient families. No containment certificate is an input.
The attributed uniform-coordinate bounds are reused. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem averagedCoordinates_eq_native {n : ℕ} (p : ℝ) :
    averagedCoordinates (n:=n) p=
      (WeightedCalderon.Profile.euclideanAverageCLM n p : Space (n+2) → Space (n+2)) := by
  funext x
  simp only [averagedCoordinates,WeightedCalderon.Profile.euclideanAverageCLM,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    WeightedCalderon.Profile.flattenScale,flattenKappa_eq_native,
    WeightedCalderon.Profile.waveCoordinate_apply,EuclideanSpace.basisFun_apply]
theorem averagedInverseCoordinates_eq_native {n : ℕ} (p : ℝ) :
    averagedInverseCoordinates (n:=n) p=
      (WeightedCalderon.Profile.euclideanAverageInverseCLM n p : Space (n+2) → Space (n+2)) := by
  funext x
  simp only [averagedInverseCoordinates,WeightedCalderon.Profile.euclideanAverageInverseCLM,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    WeightedCalderon.Profile.flattenScale,flattenKappa_eq_native,
    WeightedCalderon.Profile.waveCoordinate_apply,EuclideanSpace.basisFun_apply]
theorem corrected_coordinates_inverse_continuous_small {n : ℕ} (p : ℝ) (hp : 1<p)
    (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ) :
    ∃ ε : ℝ,0<ε ∧ ∀ h : ℝ,0<h → h<ε →
      Continuous (correctedFlattenInverse p h
        (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M)) := by
  obtain ⟨C⟩ := WeightedCalderon.Profile.exists_finite_slowCoordinateControl
    (toNativeProfileCoefficients d) M (0 : Fin (n+2)) 1
  refine ⟨C.radius,C.radius_pos,?_⟩
  intro h hh hs
  have hs' : |h|<C.radius := by simpa only [abs_of_pos hh] using hs
  rw [correctedFlattenInverse_eq_native p hp (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) C h hh.ne' hs']
  exact (WeightedCalderon.Profile.correctedFlattenHomeomorph n p hp
    (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) C h hh.ne' hs').symm.continuous
theorem corrected_coordinates_fixed_domains {n : ℕ} (p : ℝ) (hp : 1<p)
    (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ)
    (K A V B : Set (Space (n+2))) (hK : IsCompact K) (hA : IsCompact A)
    (hV : IsOpen V) (hB : IsOpen B)
    (hKV : MapsTo (averagedCoordinates p) K V)
    (hAB : MapsTo (averagedInverseCoordinates p) A B) :
    ∃ ε : ℝ,0<ε ∧ ∀ h : ℝ,0<h → h<ε →
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      MapsTo (correctedFlatten p h ell theta) K V ∧
      IsCompact (correctedFlatten p h ell theta '' K) ∧
      MapsTo (correctedFlattenInverse p h ell theta) A B ∧
      IsCompact (correctedFlattenInverse p h ell theta '' A) := by
  obtain ⟨C⟩ := WeightedCalderon.Profile.exists_finite_slowCoordinateControl
    (toNativeProfileCoefficients d) M (0 : Fin (n+2)) 1
  obtain ⟨ε,hε,hεR,hMaps⟩ := WeightedCalderon.Profile.correctedFlatten_fixed_domains
    n p hp (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) C
    (WeightedCalderon.Profile.finiteAmplitudeFamily_compact_slow_support d.ell d.ell_compact M)
    (WeightedCalderon.Profile.finiteAmplitudeFamily_compact_slow_support d.theta d.theta_compact M)
    K A V B hK hA hV hB
    (by simpa only [averagedCoordinates_eq_native] using hKV)
    (by simpa only [averagedInverseCoordinates_eq_native] using hAB)
  refine ⟨ε,hε,?_⟩
  intro h hh hs
  have hs' : |h|<C.radius := by
    rw [abs_of_pos hh]
    exact lt_of_lt_of_le hs hεR
  obtain ⟨hF,hFc,hI⟩ := hMaps h hh hs
  dsimp only
  simpa only [correctedFlatten_eq_native p hp,
    correctedFlattenInverse_eq_native p hp (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) C h hh.ne' hs'] using!
      And.intro hF (And.intro hFc (hI hs'))

end PalomarPaper
