module

public import CompactDistributionOrder
public import BoundedFactorExtension

/-! Every genuine distribution restricted to one compact support factors
through a bounded functional on a finite Banach product of the actual
supremum-norm spatial jets. The order and functional are derived, rather
than supplied. This permits actual norm-calculus and integral commutation
without treating the test-function LF space as a normed space.
AI-author Codex AI; pinned Mathlib fixed-support
seminorm topology and proved Hahn-Banach extension are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set TopologicalSpace
open scoped Distributions BoundedContinuousFunction NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev CompactJetTarget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) := (i : Fin (r+1)) → E →ᵇ (E [×(i : ℕ)]→L[ℝ] ℝ)

-- Canonical norm/module instances; the direct CLM construction follows the
-- root-authored, independently reviewed UniformSobolevFlux instance pattern.
local instance compactJetTargetNormedSpace (r : Nat) :
    NormedSpace ℝ (CompactJetTarget E r) := Pi.normedSpace
local instance compactJetTargetModule (r : Nat) :
    Module ℝ (CompactJetTarget E r) := (compactJetTargetNormedSpace r).toModule
local instance compactJetDualNormedAddCommGroup (r : Nat) :
    NormedAddCommGroup (CompactJetTarget E r →L[ℝ] ℝ) := by
  convert! (ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := CompactJetTarget E r)
    (F := ℝ) (σ₁₂ := RingHom.id ℝ))

def compactJetMap (K : Compacts E) (r : ℕ) :
    𝓓_{K}(E,ℝ) →L[ℝ] CompactJetTarget E r :=
  ContinuousLinearMap.pi (fun i =>
    ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ (i : ℕ))

theorem compactJet_seminorm_le_norm (K : Compacts E) (r i : ℕ) (hi : i ≤ r)
    (φ : 𝓓_{K}(E,ℝ)) :
    ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K i φ ≤ ‖compactJetMap K r φ‖ := by
  change ‖ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i φ‖ ≤ _
  simpa [compactJetMap] using
    (norm_le_pi_norm (compactJetMap K r φ) (⟨i,by omega⟩ : Fin (r+1)))

theorem exists_compact_distribution_jet_functional
    (Ω : Opens E) (T : 𝓓'(Ω,ℝ)) (K : Compacts E) (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (r : ℕ) (C : ℝ≥0) (ℓ : CompactJetTarget E r →L[ℝ] ℝ),
      C ≠ 0 ∧ ‖ℓ‖ ≤ (C : ℝ) ∧
      ∀ φ : 𝓓_{K}(E,ℝ),
        ℓ (compactJetMap K r φ) = T (TestFunction.ofSupportedIn hKΩ φ) := by
  obtain ⟨s,C,hC,hbound⟩ :=
    exists_compact_distribution_finite_order_bound Ω T K hKΩ
  let r := s.sup id
  have hsup : s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ≤
      (normSeminorm ℝ (CompactJetTarget E r)).comp (compactJetMap K r).toLinearMap := by
    apply Finset.sup_le
    intro i hi
    intro φ
    exact compactJet_seminorm_le_norm K r i (by change i ≤ s.sup id; exact Finset.le_sup (f := id) hi) φ
  have hb (φ : 𝓓_{K}(E,ℝ)) :
      ‖T (TestFunction.ofSupportedIn hKΩ φ)‖ ≤
        (C : ℝ) * ‖compactJetMap K r φ‖ :=
    (hbound φ).trans (mul_le_mul_of_nonneg_left (hsup φ) C.coe_nonneg)
  obtain ⟨ℓ,hℓ,hNorm⟩ := exists_bounded_factor_extension
    (B := CompactJetTarget E r)
    (compactJetMap K r).toLinearMap
    (T.comp (TestFunction.ofSupportedInCLM ℝ hKΩ)).toLinearMap C
    (by intro φ; convert! hb φ using 1)
  exact ⟨r,C,ℓ,hC,hNorm,hℓ⟩


end WeightedCalderon.DistributionRegularity
end
