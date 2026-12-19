module
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! Total physical representatives of a genuine homeomorphism between actual
open subsets. The map agrees with that same homeomorphism on its real domain;
concrete smooth local chart germs prove its actual C-infinity there. This
generic local calculus step does not construct a collar or assume a desired
global PDE/gauge result. The source specialization derives every chart germ
from the SAME foot/time paired normal flow. Codex AI;
pinned Mathlib homeomorphism and local smooth calculus attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def physicalCollarTransition {U V : Set E} (H : U ≃ₜ V) (z : E) : E := by
  classical
  exact if hz : z∈U then (H ⟨z,hz⟩ : E) else z

theorem physicalCollarTransition_apply {U V : Set E} (H : U ≃ₜ V) (z : U) :
    physicalCollarTransition H (z : E)=(H z : E) := by
  simp only [physicalCollarTransition,dif_pos z.property]

theorem physicalCollarTransition_contDiffOn_of_chart_germs
    {U V : Set E} (H : U ≃ₜ V)
    (hChart : ∀ z∈U,
      ∃ (e₁ e₂ : OpenPartialHomeomorph P E),
        z∈e₁.target ∧ ContDiff ℝ ∞ e₂ ∧
        ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
        ∀ᶠ y in 𝓝 z,physicalCollarTransition H y=e₂ (e₁.symm y)) :
    ContDiffOn ℝ ∞ (physicalCollarTransition H) U := by
  intro z hz
  obtain ⟨e₁,e₂,hzT,he₂,he₁i,hEq⟩ := hChart z hz
  have hi : ContDiffAt ℝ ∞ e₁.symm z :=
    he₁i.contDiffAt (e₁.open_target.mem_nhds hzT)
  have hc : ContDiffAt ℝ ∞ (fun y => e₂ (e₁.symm y)) z :=
    he₂.contDiffAt.comp z hi
  exact (hc.congr_of_eventuallyEq hEq).contDiffWithinAt

end WeightedCalderon.GreenSource
