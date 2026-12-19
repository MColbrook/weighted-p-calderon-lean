module
public import ConnectedLipschitzBoxObservation
public import FiniteBoxSmoothPreimageLipschitzBoundary
/-! Physical connected Lipschitz windows in genuine smooth coordinates.
All finite boxes and their separating faces are constructed internally and
retained through the actual smooth homeomorphism. The boundary graph property
uses actual continuous linear coordinates, not an assumed chart certificate.
Codex AI; finite geometry and derivative frames reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_connected_lipschitz_physical_box_observation
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₜ (Fin (n+1) → ℝ))
    (he : ContDiff ℝ 1 e) (hei : ContDiff ℝ 1 e.symm)
    (U K : Set E) (hU : IsOpen U) (hConn : IsConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (a0 b0 : Fin (n+1) → ℝ)
    (hB0U : e ⁻¹' openCoordinateBox a0 b0 ⊆ U)
    (hB0ne : (openCoordinateBox a0 b0).Nonempty) :
    ∃ V : Set E, IsOpen V ∧ IsConnected V ∧
      Bornology.IsBounded V ∧ IsCompact (closure V) ∧
      HasAmbientLipschitzGraphBoundary n V ∧ K ⊆ V ∧
      e ⁻¹' openCoordinateBox a0 b0 ⊆ V ∧ V ⊆ U ∧
      closure V ⊆ closure (e ⁻¹' openCoordinateBox a0 b0) ∪ U := by
  classical
  let Uc := e.symm ⁻¹' U
  let Kc := e.symm ⁻¹' K
  have hUcEq : Uc = e '' U := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [Uc, mem_preimage, e.symm_apply_apply] using hx
  have hKcEq : Kc = e '' K := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [Kc, mem_preimage, e.symm_apply_apply] using hx
  have hUc : IsOpen Uc := hU.preimage e.symm.continuous
  have hUcconn : IsConnected Uc := by
    rw [hUcEq]
    exact hConn.image e e.continuous.continuousOn
  have hKc : IsCompact Kc := by rw [hKcEq]; exact hK.image e.continuous
  have hKUc : Kc ⊆ Uc := preimage_mono hKU
  have hBUc : openCoordinateBox a0 b0 ⊆ Uc := by
    intro y hy
    apply hB0U
    change e (e.symm y) ∈ openCoordinateBox a0 b0
    rwa [e.apply_symm_apply]
  obtain ⟨Vc, hVc, hVcconn, _hVcBound, hVccompact, _hVcLip,
      hKVc, hBVc, hVUc, hclVUc, I, s, a, b, hwidth, hsep, hRep⟩ :=
    exists_connected_lipschitz_box_observation
      Uc Kc hUc hUcconn hKc hKUc a0 b0 hBUc hB0ne
  let V := e ⁻¹' Vc
  have hVEq : V = e.symm '' Vc := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ Vc
      rwa [e.apply_symm_apply]
  have hVconn : IsConnected V := by
    rw [hVEq]
    exact hVcconn.image e.symm e.symm.continuous.continuousOn
  have hVcompact : IsCompact (closure V) := by
    rw [hVEq, ← e.symm.image_closure]
    exact hVccompact.image e.symm.continuous
  have hVLip : HasAmbientLipschitzGraphBoundary n V := by
    change HasAmbientLipschitzGraphBoundary n (e ⁻¹' Vc)
    rw [hRep]
    exact finite_boxes_smooth_preimage_lipschitz_boundary e he hei s a b hwidth hsep
  have hVU : V ⊆ U := by
    intro x hx
    have hh := hVUc hx
    change e.symm (e x) ∈ U at hh
    rwa [e.symm_apply_apply] at hh
  have hclV : closure V ⊆ closure (e ⁻¹' openCoordinateBox a0 b0) ∪ U := by
    change closure (e ⁻¹' Vc) ⊆ _
    rw [← e.preimage_closure]
    intro x hx
    rcases hclVUc hx with hB | hU
    · apply Or.inl
      rw [← e.preimage_closure]
      exact hB
    · apply Or.inr
      change e.symm (e x) ∈ U at hU
      rwa [e.symm_apply_apply] at hU
  refine ⟨V, hVc.preimage e.continuous, hVconn,
    hVcompact.isBounded.subset subset_closure, hVcompact, hVLip, ?_,
    (preimage_mono hBVc), hVU, hclV⟩
  intro x hx
  apply hKVc
  change e.symm (e x) ∈ K
  rwa [e.symm_apply_apply]

end WeightedCalderon.ObservationGeometry
