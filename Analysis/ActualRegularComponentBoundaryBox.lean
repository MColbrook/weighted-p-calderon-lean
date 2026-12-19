module
public import ActualGlobalSmoothBoundaryBoxChart
public import PositiveHalfBoxGeometry
public import BoundaryJoinedRegular
/-! A real boundary half-box inside the SAME original regular component.
Only original smooth-domain geometry, continuous closed background and actual
component contact are used. Its compact closure lies in the true accessible
room; every point of a genuine relatively open boundary patch lies in its
closure. Codex AI; actual source chart and attributed
boundary accessibility/component topology reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Metric Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_regular_component_boundary_box
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (a : Space (m+1) → Space (m+1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (seed : Space (m+1))
    (hSeed : seed ∈ (D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0})
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (hPn : a P ≠ 0)
    (hPcl : P ∈ closure (connectedComponentIn
      ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed))
    (Z : Set (Space (m+1))) (hZ : IsOpen Z) (hPZ : P ∈ Z) :
    ∃ (e : Space (m+1) ≃ₜ (Fin (m+1) → ℝ)) (r : ℝ),
      0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) e ∧ ContDiff ℝ (⊤ : ℕ∞) e.symm ∧ e P = 0 ∧
      let B := e ⁻¹' positiveHalfBox (r / 2)
      let C := connectedComponentIn
        ((D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}) seed
      B ⊆ C ∧ IsCompact (closure B) ∧
      closure B ⊆ exteriorAccessible D.carrier a ∧ closure B ⊆ Z ∧
      ∃ W : Set (Space (m+1)), IsOpen W ∧ P ∈ W ∧ W ⊆ Z ∧
        (D.carrier : Set (Space (m+1))) ∩ W ⊆ B ∧
        frontier (D.carrier : Set (Space (m+1))) ∩ W ⊆ closure B := by
  classical
  let S := (D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0}
  let C := connectedComponentIn S seed
  have hPA : P ∈ exteriorAccessible D.carrier a :=
    boundary_mem_exteriorAccessible D a ha P hP hPn
  obtain ⟨e, r, hr, he, hei, heP, hClosed, hSide⟩ :=
    BoundaryGeometry.exists_actual_global_smooth_boundary_box_chart D P hP
      (exteriorAccessible D.carrier a ∩ Z)
      ((exteriorAccessible_isOpen D.carrier a).inter hZ) ⟨hPA, hPZ⟩
  let Q := positiveHalfBox (n := m) (r / 2)
  let B := e ⁻¹' Q
  have hQr : closure Q ⊆ closedBall (0 : Fin (m+1) → ℝ) r :=
    (closure_positiveHalfBox_subset_closedBall (r / 2)).trans
      (closedBall_subset_closedBall (by linarith : r / 2 ≤ r))
  have hBcl : closure B ⊆ e.symm '' closedBall (0 : Fin (m+1) → ℝ) r := by
    rw [← e.preimage_closure]
    intro x hx
    exact ⟨e x, hQr hx, e.symm_apply_apply x⟩
  have hBcompact : IsCompact (closure B) :=
    ((isCompact_closedBall (0 : Fin (m+1) → ℝ) r).image
      e.symm.continuous).of_isClosed_subset isClosed_closure hBcl
  have hBA : closure B ⊆ exteriorAccessible D.carrier a :=
    fun x hx => (hClosed (hBcl hx)).1
  have hBZ : closure B ⊆ Z := fun x hx => (hClosed (hBcl hx)).2
  have hBΩ : B ⊆ (D.carrier : Set (Space (m+1))) := by
    intro x hx
    have hxball := hQr (subset_closure hx)
    have hs := hSide (e x) hxball
    rw [e.symm_apply_apply] at hs
    exact hs.mpr hx.2
  have hBS : B ⊆ S := by
    intro x hx
    have hpair : x ∈ (D.carrier : Set (Space (m+1))) ∩ regularNeighborhood D.carrier a :=
      ⟨hBΩ hx, exteriorAccessible_subset_regularNeighborhood D.carrier a
        (hBA (subset_closure hx))⟩
    rw [regularNeighborhood_inter_domain D a ha] at hpair
    exact hpair
  have hBimage : B = e.symm '' Q := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ Q
      rwa [e.apply_symm_apply]
  have hBconn : IsConnected B := by
    rw [hBimage]
    exact (positiveHalfBox_isConnected (by positivity : 0 < r / 2)).image
      e.symm e.symm.continuous.continuousOn
  let W := e ⁻¹' ball (0 : Fin (m+1) → ℝ) (r / 4)
  have hW : IsOpen W := isOpen_ball.preimage e.continuous
  have hPW : P ∈ W := by
    change e P ∈ ball 0 (r / 4)
    rw [heP]
    exact mem_ball_self (by positivity)
  have hWZ : W ⊆ Z := by
    intro x hx
    have hball : e x ∈ closedBall (0 : Fin (m+1) → ℝ) r :=
      ball_subset_closedBall ((ball_subset_ball (by linarith : r / 4 ≤ r)) hx)
    have hxO := hClosed (mem_image_of_mem e.symm hball)
    simpa only [e.symm_apply_apply] using hxO.2
  have hΩW : (D.carrier : Set (Space (m+1))) ∩ W ⊆ B := by
    rintro x ⟨hxΩ, hxW⟩
    have hxball : e x ∈ closedBall (0 : Fin (m+1) → ℝ) r :=
      ball_subset_closedBall ((ball_subset_ball (by linarith : r / 4 ≤ r)) hxW)
    have hs := hSide (e x) hxball
    rw [e.symm_apply_apply] at hs
    exact ⟨(ball_subset_ball (by linarith : r / 4 ≤ r / 2)) hxW, hs.mp hxΩ⟩
  have hfreq := (mem_closure_iff_frequently.mp hPcl).and_eventually (hW.mem_nhds hPW)
  obtain ⟨x, hxC, hxW⟩ := hfreq.exists
  have hxΩ := (connectedComponentIn_subset S seed hxC).1
  have hxB : x ∈ B := hΩW ⟨hxΩ, hxW⟩
  have hBC : B ⊆ C := by
    have hh := hBconn.isPreconnected.subset_connectedComponentIn hxB hBS
    rw [← connectedComponentIn_eq hxC] at hh
    exact hh
  have hΓB : frontier (D.carrier : Set (Space (m+1))) ∩ W ⊆ closure B := by
    rintro y ⟨hyΓ, hyW⟩
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp hyΓ.1).and_eventually
      (hW.mem_nhds hyW)).mono (fun z hz => hΩW ⟨hz.1, hz.2⟩)
  exact ⟨e, r, hr, he, hei, heP, hBC, hBcompact, hBA, hBZ, W, hW, hPW, hWZ, hΩW, hΓB⟩

end WeightedCalderon.ObservationGeometry
