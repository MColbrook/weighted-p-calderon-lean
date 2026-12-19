module
public import PhysicalCollarTransitionIdentities
import Mathlib.Tactic

/-! Genuine smooth physical transition from paired actual parameter charts.
The homeomorphisms have the SAME parameter values, and concrete local chart
images are open. Their exact equations derive the physical chart germ
e2 ∘ e1.inverse, hence C-infinity on the entire actual first physical image.
There is no supplied smoothness/germ certificate for the desired transition.
New Codex AI; pinned local calculus and exact
homeomorphism identities are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {Q E P : Type*} [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem physicalCollarTransition_contDiffOn_of_parameter_charts
    (V : Set Q) (E₁ E₂ : Q → E)
    (H₁ : V ≃ₜ (E₁ '' V)) (H₂ : V ≃ₜ (E₂ '' V))
    (hH₁ : ∀ q,(H₁ q : E)=E₁ (q : Q))
    (hH₂ : ∀ q,(H₂ q : E)=E₂ (q : Q))
    (hLocal : ∀ q : V,
      ∃ (e₁ e₂ : OpenPartialHomeomorph P E) (C : Q → P) (N : Set Q),
        (q : Q)∈N ∧ IsOpen (E₁ '' (N ∩ V)) ∧
        (∀ p∈N,C p∈e₁.source) ∧
        (∀ p∈N,E₁ p=e₁ (C p)) ∧
        (∀ p∈N,E₂ p=e₂ (C p)) ∧
        ContDiff ℝ ∞ e₂ ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target) :
    ContDiffOn ℝ ∞ (physicalCollarTransition (H₁.symm.trans H₂)) (E₁ '' V) := by
  let H := H₁.symm.trans H₂
  have hPoint (q : V) :
      physicalCollarTransition H (E₁ (q : Q))=E₂ (q : Q) := by
    have h := physicalCollarTransition_same_parameter H₁ H₂ q
    rw [hH₁ q,hH₂ q] at h
    exact h
  apply physicalCollarTransition_contDiffOn_of_chart_germs (P := P) H
  rintro z ⟨q,hq,rfl⟩
  obtain ⟨e₁,e₂,C,N,hqN,hImageOpen,hCS,hEq₁,hEq₂,he₂,he₁i⟩ :=
    hLocal (⟨q,hq⟩ : V)
  have hzT : E₁ q∈e₁.target := by
    rw [hEq₁ q hqN]
    exact e₁.map_source (hCS q hqN)
  refine ⟨e₁,e₂,hzT,he₂,he₁i,?_⟩
  have hzImage : E₁ q∈E₁ '' (N ∩ V) := ⟨q,⟨hqN,hq⟩,rfl⟩
  filter_upwards [hImageOpen.mem_nhds hzImage] with y hy
  obtain ⟨p,hp,rfl⟩ := hy
  calc
    _ = E₂ p := hPoint (⟨p,hp.2⟩ : V)
    _ = e₂ (C p) := hEq₂ p hp.1
    _ = e₂ (e₁.symm (E₁ p)) := by
      rw [hEq₁ p hp.1,e₁.left_inv (hCS p hp.1)]

end WeightedCalderon.GreenSource
