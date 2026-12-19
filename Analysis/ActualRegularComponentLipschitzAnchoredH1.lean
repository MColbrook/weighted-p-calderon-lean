module
public import ActualRegularComponentLipschitzObservation
public import ActualAccessibleSubdomainAnchoredH1
/-! Literal manuscript570--584 geometry plus the ONE displayed weighted H1
estimate on the SAME constructed connected Lipschitz domain. Genuine original
rough W01p states use the SAME restricted canonical ambient reader; both weak
graph rows and zero exterior values survive. No tube, positive-band, reader,
ellipticity or Poincare certificate is supplied.
Codex AI; source-only finite tube geometry and closed
anchored all-W01p completion machinery reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set
open WeightedCalderon.WeakProblem
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_regular_component_lipschitz_anchored_H1
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (gamma : Space (m+1) → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (a : Space (m+1) → Space (m+1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (seed : Space (m+1))
    (hSeed : seed ∈ (D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0})
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (hPn : a P ≠ 0)
    (hPcl : P ∈ closure (connectedComponentIn
      ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed))
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hKC : K ⊆ connectedComponentIn
      ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed)
    (Z : Set (Space (m+1))) (hZ : IsOpen Z) (hPZ : P ∈ Z) :
    ∃ (V : Set (Space (m+1))) (hV : IsOpen V), IsConnected V ∧
      Bornology.IsBounded V ∧ IsCompact (closure V) ∧
      HasAmbientLipschitzGraphBoundary m V ∧ K ⊆ V ∧
      V ⊆ connectedComponentIn
        ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed ∧
      closure V ⊆ Accessibility.exteriorAccessible D.carrier a ∧
      HasCanonicalWeightedH1Observation D hp gamma hgamma a ha V hV ∧
      ∃ W : Set (Space (m+1)), IsOpen W ∧ P ∈ W ∧ W ⊆ Z ∧
        V ∩ W = (D.carrier : Set (Space (m+1))) ∩ W ∧
        frontier (D.carrier : Set (Space (m+1))) ∩ W ⊆ frontier V := by
  obtain ⟨V, hV, hConn, hBound, hVc, hLip, hKV, hVC, hVA,
      W, hW, hPW, hWZ, hEq, hΓ⟩ :=
    exists_actual_regular_component_lipschitz_observation
      D a ha seed hSeed P hP hPn hPcl K hK hKC Z hZ hPZ
  have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) :=
    hVC.trans ((connectedComponentIn_subset _ seed).trans inter_subset_left)
  have hObs := actual_canonical_weighted_H1_observation
    D hp gamma hgamma a ha V hV hVc hVA hVΩ
  exact ⟨V, hV, hConn, hBound, hVc, hLip, hKV, hVC, hVA, hObs,
    W, hW, hPW, hWZ, hEq, hΓ⟩

def actualSuperquadraticExponentFact {p : ℝ} (hp : 2 < p) :
    Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)⟩

/-- Source-only regular-component/joined-regular-patch version. The component
contact point, anchor patch and numerical observation constants are all chosen
internally. The harmless exponent instance is proved from p>2, not supplied. -/
theorem exists_actual_boundary_joined_lipschitz_anchored_H1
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
      ∃ (P : Space (m+1)) (W : Set (Space (m+1))),
        P ∈ frontier (D.carrier : Set (Space (m+1))) ∩ Z ∧
        IsOpen W ∧ P ∈ W ∧ W ⊆ Z ∧
        V ∩ W = (D.carrier : Set (Space (m+1))) ∩ W ∧
        frontier (D.carrier : Set (Space (m+1))) ∩ W ⊆ frontier V := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := actualSuperquadraticExponentFact hp
  obtain ⟨P, hPcl, hPΓ, hPZ⟩ := hJoin
  obtain ⟨V, hV, hConn, hBound, hVc, hLip, hKV, hVC, hVA, hObs,
      W, hW, hPW, hWZ, hEq, hFront⟩ :=
    exists_actual_regular_component_lipschitz_anchored_H1
      D hp gamma hgamma a ha seed hSeed P hPΓ (hΓ P ⟨hPΓ, hPZ⟩)
      hPcl K hK hKC Z hZ hPZ
  exact ⟨V, hV, hConn, hBound, hVc, hLip, hKV, hVC, hVA, hObs,
    P, W, ⟨hPΓ, hPZ⟩, hW, hPW, hWZ, hEq, hFront⟩

end WeightedCalderon.ObservationGeometry
