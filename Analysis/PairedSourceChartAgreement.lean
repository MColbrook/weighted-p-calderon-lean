module

public import PairedSourceCoordinates

/-! Actual metric, Green and all source-function agreement in the common
paired-chart overlap image. The physical agreement hypotheses remain explicit;
neither measured DN equality nor continued isometry is assumed to imply them
without a separate proof. Inverse maps and their true derivatives agree on
the actual open image, so the real pullback metrics agree there.
Author: Codex AI primary Codex AI. Reuse: Mathlib partial-homeomorphism identities,
genuine derivative germ locality and the checked paired physical source charts. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem paired_chart_inverse_on_overlap
    (e₁ e₂ : OpenPartialHomeomorph Y Y) (W : Set Y)
    (hEq : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source))) :
    let T := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
    EqOn e₁.symm e₂.symm T ∧ MapsTo e₁.symm T W ∧ MapsTo e₂.symm T W ∧
      T ⊆ e₁.target ∩ e₂.target := by
  have hi (x : Y) (hx : x ∈ W ∩ (e₁.source ∩ e₂.source)) :
      e₂.symm (e₁ x) = x := by rw [hEq hx,e₂.left_inv hx.2.2]
  refine ⟨?_,?_,?_,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    exact (e₁.left_inv hx.2.1).trans (hi x hx).symm
  · rintro y ⟨x,hx,rfl⟩
    rw [e₁.left_inv hx.2.1]
    exact hx.1
  · rintro y ⟨x,hx,rfl⟩
    rw [hi x hx]
    exact hx.1
  · rintro y ⟨x,hx,rfl⟩
    refine ⟨e₁.map_source hx.2.1,?_⟩
    rw [hEq hx]
    exact e₂.map_source hx.2.2

theorem paired_chart_source_agreement
    (e₁ e₂ : OpenPartialHomeomorph Y Y) (W : Set Y)
    (hEq : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source)))
    {u₁ u₂ : Y → ℝ} (hu : EqOn u₁ u₂ W) :
    EqOn (u₁ ∘ e₁.symm) (u₂ ∘ e₂.symm)
      (e₁ '' (W ∩ (e₁.source ∩ e₂.source))) := by
  obtain ⟨hi,hW₁,hW₂,ht⟩ := paired_chart_inverse_on_overlap e₁ e₂ W hEq
  intro y hy
  exact (hu (hW₁ hy)).trans (congrArg u₂ (hi hy))

theorem paired_chart_metric_agreement
    (e₁ e₂ : OpenPartialHomeomorph Y Y) {W : Set Y} (hW : IsOpen W)
    (hEq : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source)))
    {g₁ g₂ : CalderonN.MetricField (m+1)} (hg : EqOn g₁ g₂ W) :
    EqOn (CalderonN.pullbackMetric g₁ e₁.symm)
      (CalderonN.pullbackMetric g₂ e₂.symm)
      (e₁ '' (W ∩ (e₁.source ∩ e₂.source))) := by
  obtain ⟨hi,hW₁,hW₂,ht⟩ := paired_chart_inverse_on_overlap e₁ e₂ W hEq
  have hT : IsOpen (e₁ '' (W ∩ (e₁.source ∩ e₂.source))) :=
    e₁.isOpen_image_of_subset_source
      (hW.inter (e₁.open_source.inter e₂.open_source)) (fun x hx => hx.2.1)
  have hD := eqOn_fderiv_of_isOpen hT hi
  intro y hy
  have hval : g₁ (e₁.symm y) = g₂ (e₂.symm y) :=
    (hg (hW₁ hy)).trans (congrArg g₂ (hi hy))
  have hJ : CalderonN.coordinateJacobian e₁.symm y =
      CalderonN.coordinateJacobian e₂.symm y :=
    congrArg (fun A : Y →L[ℝ] Y => CalderonN.coordinateMatrix A) (hD hy)
  simp only [CalderonN.pullbackMetric,hJ,hval]

theorem paired_chart_green_agreement
    (e₁ e₂ : OpenPartialHomeomorph Y Y) (W : Set Y)
    (hEq : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source)))
    {G₁ G₂ : Y × Y → ℝ} (hG : EqOn G₁ G₂ (CalderonN.OffDiagonal W)) :
    EqOn (fun p => G₁ (e₁.symm p.1,e₁.symm p.2))
      (fun p => G₂ (e₂.symm p.1,e₂.symm p.2))
      (CalderonN.OffDiagonal (e₁ '' (W ∩ (e₁.source ∩ e₂.source)))) := by
  obtain ⟨hi,hW₁,hW₂,ht⟩ := paired_chart_inverse_on_overlap e₁ e₂ W hEq
  intro p hp
  have hn : e₁.symm p.1 ≠ e₁.symm p.2 :=
    fun h => hp.2.2 (e₁.symm.injOn (ht hp.1).1 (ht hp.2.1).1 h)
  exact (hG ⟨hW₁ hp.1,hW₁ hp.2.1,hn⟩).trans
    (congrArg G₂ (Prod.ext (hi hp.1) (hi hp.2.1)))

end WeightedCalderon.GreenSource
end
