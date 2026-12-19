module
public import ActualRegularComponentLipschitzAnchoredH1
public import FiniteBallTubeObservationCover
/-! Final literal finite balls/tubes plus SAME-D weighted H1 observation.
The true anchor patch meets the SAME D in nonempty interior. All witnesses
are constructed before all rough original states. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Filter
open WeightedCalderon.WeakProblem
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_boundary_joined_finite_tube_H1_observation
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 2 < p)
    (gamma : Space (m+1) → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (a : Space (m+1) → Space (m+1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (seed : Space (m+1))
    (hSeed : seed ∈ (D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0})
    (Z : Set (Space (m+1))) (hZ : IsOpen Z)
    (hΓ : ∀ P ∈ frontier (D.carrier : Set (Space (m+1))) ∩ Z, a P ≠ 0)
    (hJoin : (closure (connectedComponentIn
      ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed) ∩
      (frontier (D.carrier : Set (Space (m+1))) ∩ Z)).Nonempty)
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hKC : K ⊆ connectedComponentIn
      ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := actualSuperquadraticExponentFact hp
    ∃ (V : Set (Space (m+1))) (hV : IsOpen V), IsConnected V ∧
      Bornology.IsBounded V ∧ IsCompact (closure V) ∧
      HasAmbientLipschitzGraphBoundary m V ∧ K ⊆ V ∧
      V ⊆ connectedComponentIn
        ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed ∧
      closure V ⊆ Accessibility.exteriorAccessible D.carrier a ∧
      HasCanonicalWeightedH1Observation D hp gamma hgamma a ha V hV ∧
      HasFiniteBallTubeCover V K ∧
      ∃ (P : Space (m+1)) (W : Set (Space (m+1))),
        P ∈ frontier (D.carrier : Set (Space (m+1))) ∩ Z ∧
        IsOpen W ∧ P ∈ W ∧ W ⊆ Z ∧ (V ∩ W).Nonempty ∧
        V ∩ W = (D.carrier : Set (Space (m+1))) ∩ W ∧
        frontier (D.carrier : Set (Space (m+1))) ∩ W ⊆ frontier V := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := actualSuperquadraticExponentFact hp
  obtain ⟨V, hV, hConn, hBound, hVc, hLip, hKV, hVC, hVA, hObs,
      P, W, hPΓ, hW, hPW, hWZ, hEq, hFront⟩ :=
    exists_actual_boundary_joined_lipschitz_anchored_H1
      D p hp gamma hgamma a ha seed hSeed Z hZ hΓ hJoin K hK hKC
  have hFamily := actual_finite_ball_tube_cover V K hV hConn hK hKV
  have hfreq := (mem_closure_iff_frequently.mp hPΓ.1.1).and_eventually (hW.mem_nhds hPW)
  obtain ⟨q, hqΩ, hqW⟩ := hfreq.exists
  have hMeet : (V ∩ W).Nonempty := by
    rw [hEq]
    exact ⟨q, hqΩ, hqW⟩
  exact ⟨V, hV, hConn, hBound, hVc, hLip, hKV, hVC, hVA, hObs, hFamily,
    P, W, hPΓ, hW, hPW, hWZ, hMeet, hEq, hFront⟩

end WeightedCalderon.ObservationGeometry
