module

public import PhysicalOffDiagonalKernel

/-! One genuinely constructed inverse rectangle contains any compact
regular source support separated from its observation point. Thus the
global patched kernel can represent an arbitrary compact off-pole source,
without an unproved partition-of-unity or local-to-global principle.
The nonempty-support clause is used only to choose a positive norm minimum;
zero sources are handled separately in the subsequent representation.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem exists_physical_rectangle_for_compact_source {m : ℕ}
    (Ω : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R) (hRΩ : R ⊆ (Ω : Set (Space (m+1))))
    (c C N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hlo : ∀ z ∈ R, c ≤ γ z) (hhi : ∀ z ∈ R, γ z ≤ C)
    (hane : ∀ z ∈ R, a z ≠ 0) (hahi : ∀ z ∈ R, ‖a z‖ ≤ N)
    (hsource : ∀ F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))), ∀ ψ : SmoothTest Ω,
      (∀ y ∈ tsupport (ψ : Space (m+1) → ℝ), a y ≠ 0) →
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (S F) y),
        gradient (ψ : Space (m+1) → ℝ) y⟫_ℝ ∂domainMeasure Ω) =
        ∫ y, F y * ψ y ∂domainMeasure Ω)
    (hsym : ∀ F G : DerivLp (m+1) 2 (Ω : Set (Space (m+1))),
      ⟪wkpBaseCoordinateCLM (S F),G⟫_ℝ = ⟪F,wkpBaseCoordinateCLM (S G)⟫_ℝ)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R) (hneK : K.Nonempty)
    (x : Space (m+1)) (hx : x ∈ R) (hxK : x ∉ K) :
    ∃ r : PhysicalKernelRectangle Ω p γ a S R, K ⊆ r.U ∧ x ∈ r.V := by
  have hKO : K ⊆ R ∩ ({x} : Set (Space (m+1)))ᶜ := by
    intro z hz
    refine ⟨hKR hz,?_⟩
    intro hzx
    have heq : z = x := mem_singleton_iff.mp hzx
    exact hxK (heq ▸ hz)
  obtain ⟨U,hU,hKU,hUsub,hUc⟩ := exists_open_between_and_isCompact_closure hK
    (hR.inter isClosed_singleton.isOpen_compl) hKO
  have hclUR : closure U ⊆ R := fun z hz => (hUsub hz).1
  have hxP : x ∈ R ∩ (closure U)ᶜ :=
    ⟨hx,fun hxu => (hUsub hxu).2 (mem_singleton x)⟩
  obtain ⟨V,hV,hxV,hVsub,hVc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    (hR.inter isClosed_closure.isOpen_compl) (singleton_subset_iff.mpr hxP)
  have hclVR : closure V ⊆ R := fun z hz => (hVsub hz).1
  have hsep : Disjoint (closure U) (closure V) :=
    Set.disjoint_left.mpr fun z hzU hzV => (hVsub hzV).2 hzU
  have hUΩ : U ⊆ (Ω : Set (Space (m+1))) := subset_closure.trans (hclUR.trans hRΩ)
  have hVΩ : V ⊆ (Ω : Set (Space (m+1))) := subset_closure.trans (hclVR.trans hRΩ)
  have hUsubR : U ⊆ R := subset_closure.trans hclUR
  have hVsubR : V ⊆ R := subset_closure.trans hclVR
  obtain ⟨z,hz⟩ := hneK
  obtain ⟨u,hu,hminU⟩ := hUc.exists_isMinOn ⟨z,subset_closure (hKU hz)⟩
    (ha.continuousOn.mono hclUR).norm
  obtain ⟨v,hv,hminV⟩ := hVc.exists_isMinOn ⟨x,subset_closure (hxV (mem_singleton x))⟩
    (ha.continuousOn.mono hclVR).norm
  let δU := ‖a u‖
  let δV := ‖a v‖
  have hδU : 0 < δU := norm_pos_iff.mpr (hane u (hclUR hu))
  have hδV : 0 < δV := norm_pos_iff.mpr (hane v (hclVR hv))
  obtain ⟨L,hL,hcol,hrow,hforward,hreverse,hPDEcol,hPDErow⟩ :=
    exists_physical_window_joint_kernel Ω S U V hU hV hUΩ hVΩ
      (hsep.mono subset_closure subset_closure) p c C δU δV N hp hc hC hδU hδV hN γ a
      (hγ.mono hUsubR) (ha.mono hUsubR) (hγ.mono hVsubR) (ha.mono hVsubR)
      (fun z hz => hlo z (hUsubR hz)) (fun z hz => hhi z (hUsubR hz))
      (fun z hz => hminU (subset_closure hz)) (fun z hz => hahi z (hUsubR hz))
      (fun z hz => hlo z (hVsubR hz)) (fun z hz => hhi z (hVsubR hz))
      (fun z hz => hminV (subset_closure hz)) (fun z hz => hahi z (hVsubR hz)) hsource hsym
  let r : PhysicalKernelRectangle Ω p γ a S R :=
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
      kernel := L
      smooth := hL
      colLp := hcol
      rowLp := hrow
      sourceRepresentation := hforward
      reverseRepresentation := hreverse
      columnPDE := hPDEcol
      rowPDE := hPDErow }
  exact ⟨r,hKU,hxV (mem_singleton x)⟩

end WeightedCalderon.GreenSource
end
