module
public import ActualRegularComponentBoundaryBox
public import ConnectedLipschitzPhysicalBoxObservation
/-! A genuine connected bounded Lipschitz observation domain in the original
regular component, containing every prescribed compact K and agreeing with the
ORIGINAL domain near a genuine boundary patch. Its entire compact closure is
actually exterior-accessible. This is the tube geometry in manuscript570--574;
the weighted estimate is composed with the SAME domain in a separate leaf.
Codex AI; actual geometry/component/accessibility
constructors reused with attribution, no supplied tube or anchor certificate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Metric Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_regular_component_lipschitz_observation
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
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
    ∃ V : Set (Space (m+1)), IsOpen V ∧ IsConnected V ∧
      Bornology.IsBounded V ∧ IsCompact (closure V) ∧
      HasAmbientLipschitzGraphBoundary m V ∧ K ⊆ V ∧
      V ⊆ connectedComponentIn
        ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed ∧
      closure V ⊆ exteriorAccessible D.carrier a ∧
      ∃ W : Set (Space (m+1)), IsOpen W ∧ P ∈ W ∧ W ⊆ Z ∧
        V ∩ W = (D.carrier : Set (Space (m+1))) ∩ W ∧
        frontier (D.carrier : Set (Space (m+1))) ∩ W ⊆ frontier V := by
  classical
  let S := (D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}
  let C := connectedComponentIn S seed
  obtain ⟨e, r, hr, he, hei, heP, hBC, hBcomp, hBA, hBZ,
      W, hW, hPW, hWZ, hΩW, hΓB⟩ :=
    exists_actual_regular_component_boundary_box D a ha seed hSeed P hP hPn hPcl Z hZ hPZ
  let B := e ⁻¹' positiveHalfBox (n := m) (r / 2)
  let a0 : Fin (m+1) → ℝ := fun j => if j = Fin.last m then 0 else -(r / 2)
  let b0 : Fin (m+1) → ℝ := fun _ => r / 2
  have hEq : e ⁻¹' openCoordinateBox a0 b0 = B := by
    dsimp [B, a0, b0]
    rw [positiveHalfBox_eq_openCoordinateBox (by positivity : 0 < r / 2)]
  have hB0ne : (openCoordinateBox a0 b0).Nonempty := by
    change (openCoordinateBox (fun j => if j = Fin.last m then 0 else -(r / 2))
      (fun _ => r / 2)).Nonempty
    rw [← positiveHalfBox_eq_openCoordinateBox (by positivity : 0 < r / 2)]
    exact positiveHalfBox_nonempty (by positivity : 0 < r / 2)
  have hCopen : IsOpen C := (regularInterior_isOpen D a ha).connectedComponentIn
  have hCconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hSeed
  have hCΩ : C ⊆ (D.carrier : Set (Space (m+1))) :=
    (connectedComponentIn_subset S seed).trans inter_subset_left
  have hCA : C ⊆ exteriorAccessible D.carrier a :=
    regular_component_joined_boundary_accessible D a ha C
      isPreconnected_connectedComponentIn (connectedComponentIn_subset S seed)
      P hP hPcl hPn
  obtain ⟨V, hVopen, hVconn, hVbound, hVcompact, hVLip,
      hKV, hBV, hVC, hVclosure⟩ :=
    exists_connected_lipschitz_physical_box_observation e
      (he.of_le (by simp)) (hei.of_le (by simp))
      C K hCopen hCconn hK hKC a0 b0 (by rwa [hEq]) hB0ne
  rw [hEq] at hBV hVclosure
  have hVAc : closure V ⊆ exteriorAccessible D.carrier a :=
    hVclosure.trans (union_subset hBA hCA)
  have hVW : V ∩ W = (D.carrier : Set (Space (m+1))) ∩ W := by
    apply Subset.antisymm
    · rintro x ⟨hxV, hxW⟩
      exact ⟨hCΩ (hVC hxV), hxW⟩
    · rintro x ⟨hxΩ, hxW⟩
      exact ⟨hBV (hΩW ⟨hxΩ, hxW⟩), hxW⟩
  have hΓV : frontier (D.carrier : Set (Space (m+1))) ∩ W ⊆ frontier V := by
    rintro x ⟨hxΓ, hxW⟩
    refine ⟨(closure_mono hBV) (hΓB ⟨hxΓ, hxW⟩), ?_⟩
    intro hxint
    have hxΩ := hCΩ (hVC (interior_subset hxint))
    apply hxΓ.2
    rw [D.carrier.isOpen.interior_eq]
    exact hxΩ
  exact ⟨V, hVopen, hVconn, hVbound, hVcompact, hVLip, hKV, hVC, hVAc,
    W, hW, hPW, hWZ, hVW, hΓV⟩

end WeightedCalderon.ObservationGeometry
