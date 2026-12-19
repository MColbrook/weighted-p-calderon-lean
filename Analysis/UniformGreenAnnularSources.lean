module

public import AnnularSmoothSources
public import UniformGreenRepresentation

/-! Genuine compact annular forcing of the constructed local Green kernel,
for every pole in a fixed separated inner window. The joint smoothness
used in its construction is proved by restricting the actual off-diagonal
kernel theorem. There is no supplied Green/source-family certificate.
New proof: Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
local notation "Kern" => uniformGreenKernel (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 theorem uniformGreenKernel_contDiffOn_separated
    (U V : Set (Space (m+1))) (hUΩ : U ⊆ (Ω : Set (Space (m+1))))
    (hVΩ : V ⊆ (Ω : Set (Space (m+1)))) (hUV : Disjoint U V) :
    ContDiffOn ℝ (⊤ : ℕ∞) Kern (U ×ˢ V) :=
  (uniformGreenKernel_smooth Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi).mono
    (fun z hz => ⟨hUΩ hz.1,hVΩ hz.2,hUV.ne_of_mem hz.1 hz.2⟩)

variable (χ : SmoothTest Ω) (B U Q : Set (Space (m+1))) (hB : IsOpen B) (hU : IsOpen U) (hQ : IsOpen Q)
    (hχone : ∀ x ∈ B, χ x = 1) (htrans : tsupport (χ : Space (m+1) → ℝ) \ B ⊆ U)
    (hUΩ : U ⊆ (Ω : Set (Space (m+1)))) (hQΩ : Q ⊆ (Ω : Set (Space (m+1)))) (hUQ : Disjoint U Q)

 def uniformGreenAnnularSource (y : Space (m+1)) (hy : y ∈ Q) : SmoothTest Ω :=
  compactAnnularSource Ω U Q hU hQ p γ a (hγ.mono hUΩ) (ha.mono hUΩ)
    (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x (hUΩ hx)))) χ B hB hχone htrans hUΩ Kern
    (uniformGreenKernel_contDiffOn_separated Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
      U Q hUΩ hQΩ hUQ) y hy

local notation "source" => uniformGreenAnnularSource Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
  χ B U Q hB hU hQ hχone htrans hUΩ hQΩ hUQ

 theorem uniformGreenAnnularSource_apply (y : Space (m+1)) (hy : y ∈ Q) (x : Space (m+1)) :
    source y hy x = linearizedCutoffRemainder p γ a χ (fun z => Kern (z,y)) x := rfl

 theorem uniformGreenAnnularSource_apply_row (y : Space (m+1)) (hy : y ∈ Q) (x : Space (m+1)) :
    source y hy x = linearizedCutoffRemainder p γ a χ (fun z => Kern (y,z)) x := by
  have he : (fun z => Kern (z,y)) = fun z => Kern (y,z) := funext fun z =>
    uniformGreenKernel_symmetric Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi z y
  change linearizedCutoffRemainder p γ a χ (fun z => Kern (z,y)) x = _
  rw [he]

 theorem uniformGreenAnnularSource_tsupport_subset (y : Space (m+1)) (hy : y ∈ Q) :
    tsupport (source y hy : Space (m+1) → ℝ) ⊆ tsupport (χ : Space (m+1) → ℝ) \ B :=
  linearizedCutoffRemainder_tsupport_subset p γ a χ (fun z => Kern (z,y)) B hB hχone

end WeightedCalderon.GreenSource
end
