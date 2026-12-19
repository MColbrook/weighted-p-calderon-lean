module

public import SuperquadraticGreenCandidate
public import CompactRegularReadingFrames

/-! One genuine weighted inverse-kernel rectangle contains any compact
regular source support separated from its observation point. Both anchored
reading maps and positive noncritical bands are constructed, including
compact supports meeting multiple boundary-joined regular components.
No common exterior anchor, global H1 representative or kernel certificate
is supplied. New proof: Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha Rstar

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne hγR haR

 theorem exists_superquadratic_rectangle_for_compact_source
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (x : Space (m+1)) (hx : x ∈ Rstar) (hxK : x ∉ K) :
    ∃ r : Rect, K ⊆ r.U ∧ x ∈ r.V := by
  have hR : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  have hKO : K ⊆ Rstar ∩ ({x} : Set (Space (m+1)))ᶜ := by
    intro z hz
    refine ⟨hKR hz,?_⟩
    intro hzx
    have heq : z = x := mem_singleton_iff.mp hzx
    exact hxK (heq ▸ hz)
  obtain ⟨δU,U,hU,hδU,hKU,hUc,hURO,hbandU,I,hi⟩ :=
    exists_compact_reading_frame_in D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne K (Rstar ∩ ({x} : Set (Space (m+1)))ᶜ)
      hK hKR (hR.inter isClosed_singleton.isOpen_compl) hKO
  have hxO : x ∈ Rstar ∩ (closure U)ᶜ := ⟨hx,fun h => (hURO h).2.2 (mem_singleton x)⟩
  obtain ⟨δV,V,hV,hδV,hxV,hVc,hVRO,hbandV,J,hj⟩ :=
    exists_local_reading_frame_in D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne (Rstar ∩ (closure U)ᶜ)
      (hR.inter isClosed_closure.isOpen_compl) x hx hxO
  have hclUR : closure U ⊆ Rstar := fun z hz => (hURO hz).1
  have hclVR : closure V ⊆ Rstar := fun z hz => (hVRO hz).1
  have hsep : Disjoint (closure U) (closure V) :=
    disjoint_left.mpr fun z hzU hzV => ((hVRO hzV).2).2 hzU
  have hUΩ : U ⊆ (D.carrier : Set (Space (m+1))) := fun z hz =>
    (boundaryJoinedRegular_subset_regular D.carrier a Γ (hclUR (subset_closure hz))).1
  have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) := fun z hz =>
    (boundaryJoinedRegular_subset_regular D.carrier a Γ (hclVR (subset_closure hz))).1
  have hUVR : U ∪ V ⊆ Rstar := union_subset (subset_closure.trans hclUR) (subset_closure.trans hclVR)
  have hUVΩ : U ∪ V ⊆ (D.carrier : Set (Space (m+1))) := union_subset hUΩ hVΩ
  obtain ⟨L,hL,hcol,hrow,hforward,hreverse,hPDEcol,hPDErow⟩ :=
    exists_jointly_smooth_window_inverse_kernel D C hp hC γ a hγm hγnonneg hγC ha
      U V hU hV hUΩ hVΩ (hsep.mono subset_closure subset_closure) I J hi hj
      c δU δV N hc hδU hδV hN (hγR.mono hUVR) (haR.mono hUVR)
      (fun z hz => hγlo z (hUVΩ hz)) (fun z hz => hγhi z (hUVΩ hz)) hbandU hbandV
      (fun z hz => hahi z (hUVΩ hz))
  let r : Rect :=
    { U := U
      V := V
      hU := hU
      hV := hV
      hUc := hUc
      hVc := hVc
      hUR := hclUR
      hVR := hclVR
      hUΩ := hUΩ
      hVΩ := hVΩ
      separated := hsep
      I := I
      J := J
      hi := hi
      hj := hj
      kernel := L
      smooth := hL
      colLp := hcol
      rowLp := hrow
      sourceRepresentation := hforward
      reverseRepresentation := hreverse
      columnPDE := hPDEcol
      rowPDE := hPDErow }
  exact ⟨r,hKU,hxV⟩

end WeightedCalderon.SuperquadraticSource
end
