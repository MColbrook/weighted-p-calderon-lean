module

public import CompactDistributionRestrictedJets

/-! True restricted Banach-jet norm control and a derived pointwise finite-jet
bound for an actual distribution on a fixed compact test support. The finite
order and bounded functional are obtained from continuity/Hahn-Banach, not
assumed. This is the norm bridge for the genuine elliptic cutoff error.
AI-author Codex AI; Mathlib finite Pi/BCF norms (Apache-2.0)
and the earlier independently reviewed distribution jet factor are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set TopologicalSpace
open scoped Distributions BoundedContinuousFunction NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance estimateJetNormedSpace (K : Compacts E) (r : ℕ) :
    NormedSpace ℝ (CompactRestrictedJetTarget E K r) := Pi.normedSpace
local instance estimateJetModule (K : Compacts E) (r : ℕ) :
    Module ℝ (CompactRestrictedJetTarget E K r) :=
  (estimateJetNormedSpace K r).toModule
local instance estimateJetDualNormedAddCommGroup (K : Compacts E) (r : ℕ) :
    NormedAddCommGroup (CompactRestrictedJetTarget E K r →L[ℝ] ℝ) := by
  convert! (ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := CompactRestrictedJetTarget E K r)
    (F := ℝ) (σ₁₂ := RingHom.id ℝ))

 theorem compactRestrictedJetMap_norm_le
    (K : Compacts E) (r : ℕ) (φ : 𝓓_{K}(E,ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hjet : ∀ i ≤ r, ∀ x ∈ (K : Set E),
      ‖iteratedFDeriv ℝ i (φ : E → ℝ) x‖ ≤ M) :
    ‖compactRestrictedJetMap K r φ‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg hM).2
  intro i
  apply (BoundedContinuousFunction.norm_le hM).2
  intro x
  simpa [compactRestrictedJetMap,BoundedContinuousFunction.compContinuousCLM_apply,
    ContDiffMapSupportedIn.structureMapCLM_top_apply] using
      hjet (i : ℕ) (by omega) x.val x.property

 theorem exists_compact_distribution_pointwise_jet_bound
    (Ω : Opens E) (T : 𝓓'(Ω,ℝ)) (K : Compacts E) (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : 𝓓_{K}(E,ℝ)) (M : ℝ), 0 ≤ M →
        (∀ i ≤ r, ∀ x ∈ (K : Set E),
          ‖iteratedFDeriv ℝ i (φ : E → ℝ) x‖ ≤ M) →
        ‖T (TestFunction.ofSupportedIn hKΩ φ)‖ ≤ C*M := by
  obtain ⟨r,C,ℓ,_hC,hNorm,hℓ⟩ :=
    exists_compact_distribution_restrictedJet_functional Ω T K hKΩ
  refine ⟨r,(C : ℝ),C.coe_nonneg,?_⟩
  intro φ M hM hjet
  calc
    _ = ‖ℓ (compactRestrictedJetMap K r φ)‖ := congrArg norm (hℓ φ).symm
    _ ≤ ‖ℓ‖ * ‖compactRestrictedJetMap K r φ‖ := by
      convert! ℓ.le_opNorm (compactRestrictedJetMap K r φ) using 1
    _ ≤ (C : ℝ)*M := mul_le_mul hNorm
      (compactRestrictedJetMap_norm_le K r φ M hM hjet)
      (norm_nonneg _) C.coe_nonneg


end WeightedCalderon.DistributionRegularity
end
