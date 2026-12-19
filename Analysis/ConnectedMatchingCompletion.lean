module

public import TopologyContinuation

/-! A connected maximal matching component fills a connected domain when
genuine connected extensions exclude every interior frontier contact.
This is the topology argument of pinned BSD-3-Clause OpenAICalderon
Proof/CalderonPatch/MaximalMatch.lean at606ebcb3305a1780744151f8455e6ab81243e8fc,
specialized to actual matching sets instead of source-evaluation records.
The displayed local-extension premise is discharged by actual physical
Green/source continuation in the application; this topological lemma alone
does not assert any PDE or inverse result. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set
open scoped Topology
set_option autoImplicit false
variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

theorem connected_matching_component_fills
    {Ω D : Set X} (hD : IsOpen D) (hDΩ : D ⊆ Ω)
    (hConn : IsConnected Ω) {seed : X} (hSeed : seed ∈ D)
    (hExtend :
      let W := connectedComponentIn D seed
      ∀ p ∈ Ω, p ∈ closure W → p ∉ W →
        ∃ E : Set X, IsPreconnected E ∧ (E ∩ W).Nonempty ∧ E ⊆ D ∧
          ∃ q ∈ E, q ∉ W) :
    connectedComponentIn D seed = Ω := by
  let W := connectedComponentIn D seed
  have hW : IsOpen W := hD.connectedComponentIn
  have hSeedW : seed ∈ W := mem_connectedComponentIn hSeed
  have hWΩ : W ⊆ Ω := (connectedComponentIn_subset D seed).trans hDΩ
  have hcl : Ω ∩ closure W ⊆ W := by
    intro p hp
    by_contra hout
    obtain ⟨E,hEConn,⟨x,hxE,hxW⟩,hED,q,hqE,hqW⟩ :=
      hExtend p hp.1 hp.2 hout
    have hqComp : q ∈ connectedComponentIn D x :=
      hEConn.subset_connectedComponentIn hxE hED hqE
    exact hqW ((connectedComponentIn_eq hxW).symm ▸ hqComp)
  have hcover : Ω ⊆ W ∪ (closure W)ᶜ := fun _ hp =>
    or_iff_not_imp_right.mpr fun h => hcl ⟨hp,not_not.mp h⟩
  have hdis : Ω ∩ (W ∩ (closure W)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.2.2 (subset_closure hx.2.1)
  rcases (isPreconnected_iff_subset_of_disjoint.mp hConn.2) W (closure W)ᶜ
    hW isClosed_closure.isOpen_compl hcover hdis with h | h
  · exact Subset.antisymm hWΩ h
  · exact False.elim ((h (hWΩ hSeedW)) (subset_closure hSeedW))

end WeightedCalderon.GreenSource
end
