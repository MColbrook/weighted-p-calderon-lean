module
public import PhysicalCollarTransition
import Mathlib.Tactic

/-! Exact source/target, inverse and same-parameter identities for the actual
physical representative of a real homeomorphism. These ordinary subtype
identities retain SAME physical points and SAME parameter. Codex AI
Codex AI; pinned Mathlib homeomorphism proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem physicalCollarTransition_mem {U V : Set E} (H : U ≃ₜ V)
    {z : E} (hz : z∈U) : physicalCollarTransition H z∈V := by
  rw [show z=(⟨z,hz⟩ : U) by rfl,physicalCollarTransition_apply H ⟨z,hz⟩]
  exact (H ⟨z,hz⟩).property

theorem physicalCollarTransition_left_inverse {U V : Set E} (H : U ≃ₜ V)
    {z : E} (hz : z∈U) :
    physicalCollarTransition H.symm (physicalCollarTransition H z)=z := by
  have h₁ := physicalCollarTransition_apply H (⟨z,hz⟩ : U)
  have h₂ := physicalCollarTransition_apply H.symm (H (⟨z,hz⟩ : U))
  rw [h₁,h₂]
  exact congrArg (fun q : U => (q : E)) (H.symm_apply_apply (⟨z,hz⟩ : U))

theorem physicalCollarTransition_same_parameter
    {Q : Type*} [TopologicalSpace Q] {U V : Set E}
    (H₁ : Q ≃ₜ U) (H₂ : Q ≃ₜ V) (q : Q) :
    physicalCollarTransition (H₁.symm.trans H₂) (H₁ q : E)=(H₂ q : E) := by
  rw [physicalCollarTransition_apply]
  exact congrArg (fun z : V => (z : E))
    (congrArg H₂ (H₁.symm_apply_apply q))

end WeightedCalderon.GreenSource
