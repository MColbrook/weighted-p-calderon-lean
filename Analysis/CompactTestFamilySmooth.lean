module

public import CompactDistributionRestrictedJets
public import SpatialFamilyJets

/-! A genuine jointly smooth real family with one compact spatial support
has norm-smooth restricted finite jets. Every actual distribution acts
smoothly on the family by its DERIVED finite-jet functional. The
LF test-function space is never assumed to be normed or differentiable.
AI-author Codex AI; Mathlib/PDEAtlas compact curry,
seminorms, calculus and Hahn-Banach retain Apache-2.0 attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set TopologicalSpace
open scoped Distributions BoundedContinuousFunction ContDiff NNReal

variable {P X : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

def compactTestFamily (K : Compacts X) (F : P × X → ℝ)
    (hF : ContDiff ℝ ∞ F)
    (hSupport : ∀ y x, x ∉ (K : Set X) → F (y,x) = 0) :
    P → 𝓓_{K}(X,ℝ) := fun y =>
  ⟨(fun x => F (y,x)),hF.comp (contDiff_const.prodMk contDiff_id),
    fun x hx => hSupport y x hx⟩

theorem compactRestrictedJetFamily_contDiff
    (K : Compacts X) (F : P × X → ℝ) (hF : ContDiff ℝ ∞ F)
    (hSupport : ∀ y x, x ∉ (K : Set X) → F (y,x) = 0) (r : ℕ) :
    ContDiff ℝ ∞ (fun y =>
      compactRestrictedJetMap K r (compactTestFamily K F hF hSupport y)) := by
  apply contDiff_pi.mpr
  intro i
  have hj := Parametric.contDiff_spatial_iteratedFDeriv F hF (i : ℕ)
  have hc := Parametric.smoothCompactCurry_contDiff
    (fun z : P × X => iteratedFDeriv ℝ (i : ℕ) (fun x => F (z.1,x)) z.2) hj K
  convert! hc using 1

theorem distribution_compact_family_contDiff
    (Ω : Opens X) (T : 𝓓'(Ω,ℝ)) (K : Compacts X) (hKΩ : (K : Set X) ⊆ Ω)
    (F : P × X → ℝ) (hF : ContDiff ℝ ∞ F)
    (hSupport : ∀ y x, x ∉ (K : Set X) → F (y,x) = 0) :
    ContDiff ℝ ∞ (fun y =>
      T (TestFunction.ofSupportedIn hKΩ (compactTestFamily K F hF hSupport y))) := by
  obtain ⟨r,C,ℓ,_hC,_hNorm,hℓ⟩ :=
    exists_compact_distribution_restrictedJet_functional Ω T K hKΩ
  have hc := ℓ.contDiff.comp (compactRestrictedJetFamily_contDiff K F hF hSupport r)
  simpa only [Function.comp_def,hℓ] using hc


end WeightedCalderon.DistributionRegularity
end
