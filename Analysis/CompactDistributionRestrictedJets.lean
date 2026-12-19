module

public import CompactDistributionJets

/-! A true distribution factors through a bounded functional on finite
spatial jets RESTRICTED TO ITS ACTUAL COMPACT SUPPORT. The finite-jet
seminorm equivalence is proved, so smooth compact curry and Bochner
integration can be applied without any arbitrary zero-extension map.
AI-author Codex AI; Mathlib fixed-support seminorms,
bounded restriction and Hahn-Banach are reused with Apache-2.0 attribution.
The canonical norm-instance pattern follows the separately reviewed
root-authored UniformSobolevFlux construction. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set TopologicalSpace
open scoped Distributions BoundedContinuousFunction NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev CompactRestrictedJetTarget (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Compacts E) (r : ℕ) :=
  (i : Fin (r+1)) → K →ᵇ (E [×(i : ℕ)]→L[ℝ] ℝ)

local instance restrictedJetTargetNormedSpace (K : Compacts E) (r : ℕ) :
    NormedSpace ℝ (CompactRestrictedJetTarget E K r) := Pi.normedSpace
local instance restrictedJetTargetModule (K : Compacts E) (r : ℕ) :
    Module ℝ (CompactRestrictedJetTarget E K r) :=
  (restrictedJetTargetNormedSpace K r).toModule
local instance restrictedJetDualNormedAddCommGroup (K : Compacts E) (r : ℕ) :
    NormedAddCommGroup (CompactRestrictedJetTarget E K r →L[ℝ] ℝ) := by
  convert! (ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := CompactRestrictedJetTarget E K r)
    (F := ℝ) (σ₁₂ := RingHom.id ℝ))

def compactRestrictedJetMap (K : Compacts E) (r : ℕ) :
    𝓓_{K}(E,ℝ) →L[ℝ] CompactRestrictedJetTarget E K r :=
  ContinuousLinearMap.pi (fun i =>
    (BoundedContinuousFunction.compContinuousCLM (E [×(i : ℕ)]→L[ℝ] ℝ) ℝ
      ⟨Subtype.val,continuous_subtype_val⟩).comp
        (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ (i : ℕ)))

theorem compactRestrictedJet_seminorm_le_norm
    (K : Compacts E) (r i : ℕ) (hi : i ≤ r) (φ : 𝓓_{K}(E,ℝ)) :
    ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K i φ ≤
      ‖compactRestrictedJetMap K r φ‖ := by
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (norm_nonneg _) i φ).2
  intro x hx
  have hpoint := (compactRestrictedJetMap K r φ
    (⟨i,by omega⟩ : Fin (r+1))).norm_coe_le_norm (⟨x,hx⟩ : K)
  have hcomp := norm_le_pi_norm (compactRestrictedJetMap K r φ)
    (⟨i,by omega⟩ : Fin (r+1))
  simpa [compactRestrictedJetMap,BoundedContinuousFunction.compContinuousCLM_apply,
    ContDiffMapSupportedIn.structureMapCLM_top_apply] using hpoint.trans hcomp

theorem exists_compact_distribution_restrictedJet_functional
    (Ω : Opens E) (T : 𝓓'(Ω,ℝ)) (K : Compacts E) (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (r : ℕ) (C : ℝ≥0) (ℓ : CompactRestrictedJetTarget E K r →L[ℝ] ℝ),
      C ≠ 0 ∧ ‖ℓ‖ ≤ (C : ℝ) ∧
      ∀ φ : 𝓓_{K}(E,ℝ),
        ℓ (compactRestrictedJetMap K r φ) = T (TestFunction.ofSupportedIn hKΩ φ) := by
  obtain ⟨s,C,hC,hbound⟩ :=
    exists_compact_distribution_finite_order_bound Ω T K hKΩ
  let r := s.sup id
  have hsup : s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ≤
      (normSeminorm ℝ (CompactRestrictedJetTarget E K r)).comp
        (compactRestrictedJetMap K r).toLinearMap := by
    apply Finset.sup_le
    intro i hi φ
    exact compactRestrictedJet_seminorm_le_norm K r i
      (by change i ≤ s.sup id; exact Finset.le_sup (f := id) hi) φ
  have hb (φ : 𝓓_{K}(E,ℝ)) :
      ‖T (TestFunction.ofSupportedIn hKΩ φ)‖ ≤
        (C : ℝ) * ‖compactRestrictedJetMap K r φ‖ :=
    (hbound φ).trans (mul_le_mul_of_nonneg_left (hsup φ) C.coe_nonneg)
  obtain ⟨ℓ,hℓ,hNorm⟩ := exists_bounded_factor_extension
    (B := CompactRestrictedJetTarget E K r)
    (compactRestrictedJetMap K r).toLinearMap
    (T.comp (TestFunction.ofSupportedInCLM ℝ hKΩ)).toLinearMap C
    (by intro φ; convert! hb φ using 1)
  exact ⟨r,C,ℓ,hC,hNorm,hℓ⟩


end WeightedCalderon.DistributionRegularity
end
