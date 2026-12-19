module

public import CompactTestFamilySmooth
public import CompactIntegralSpatialJets

/-! A true distribution commutes with the integral of a genuinely smooth
common-compact-support family. Its finite-order jet factor is derived from
continuity, and the actual Banach jet integral is identified pointwise using
proved differentiation under the integral. No Bochner integration on the LF
test space and no distributional interchange certificate is assumed.
AI-author Codex AI; Mathlib/PDEAtlas seminorms, compact curry,
Hahn-Banach and Bochner integration retain Apache-2.0 attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped Distributions BoundedContinuousFunction ContDiff NNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

local instance integralJetNormedAddCommGroup (K : Compacts X) (r : ℕ) :
    NormedAddCommGroup (CompactRestrictedJetTarget X K r) := Pi.normedAddCommGroup
local instance integralJetNormedSpace (K : Compacts X) (r : ℕ) :
    NormedSpace ℝ (CompactRestrictedJetTarget X K r) := Pi.normedSpace
local instance integralJetModule (K : Compacts X) (r : ℕ) :
    Module ℝ (CompactRestrictedJetTarget X K r) :=
  (integralJetNormedSpace K r).toModule

def compactTestIntegral (K : Compacts X) (F : Y × X → ℝ)
    (hF : ContDiff ℝ ∞ F)
    (hSupport : ∀ y x, x ∉ (K : Set X) → F (y,x) = 0)
    (L : Set Y) (hL : IsCompact L) : 𝓓_{K}(X,ℝ) :=
  by
    refine ⟨(fun x => ∫ y in L, F (y,x)),?_,?_⟩
    · exact Parametric.contDiff_compactIntegral (fun z : X × Y => F (z.2,z.1))
        (hF.comp (contDiff_snd.prodMk contDiff_fst)) L hL
    · intro x hx
      change (∫ y in L, F (y,x)) = 0
      have hz : ∀ y, F (y,x) = 0 := fun y => hSupport y x hx
      simp only [hz,integral_zero]

theorem compactRestrictedJetMap_integral
    (K : Compacts X) (F : Y × X → ℝ) (hF : ContDiff ℝ ∞ F)
    (hSupport : ∀ y x, x ∉ (K : Set X) → F (y,x) = 0)
    (L : Set Y) (hL : IsCompact L) (r : ℕ) :
    compactRestrictedJetMap K r (compactTestIntegral K F hF hSupport L hL) =
      ∫ y in L, compactRestrictedJetMap K r (compactTestFamily K F hF hSupport y) := by
  have hI : IntegrableOn (fun y =>
      compactRestrictedJetMap K r (compactTestFamily K F hF hSupport y)) L :=
    (compactRestrictedJetFamily_contDiff K F hF hSupport r).continuous.continuousOn.integrableOn_compact hL
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  let E : CompactRestrictedJetTarget X K r →L[ℝ] (X [×(i : ℕ)]→L[ℝ] ℝ) :=
    by
      let pr : CompactRestrictedJetTarget X K r →L[ℝ]
          K →ᵇ (X [×(i : ℕ)]→L[ℝ] ℝ) :=
        ContinuousLinearMap.proj (R := ℝ)
          (φ := fun j : Fin (r+1) => K →ᵇ (X [×(j : ℕ)]→L[ℝ] ℝ)) i
      exact (BoundedContinuousFunction.evalCLM (𝕜 := ℝ) x).comp pr
  have heval := E.integral_comp_comm hI
  have hj := Parametric.iteratedFDeriv_compactIntegral_spatial F hF L hL (i : ℕ) (x : X)
  calc
    _ = iteratedFDeriv ℝ (i : ℕ) (fun z => ∫ y in L, F (y,z)) (x : X) := by
      simp only [compactRestrictedJetMap,ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply,BoundedContinuousFunction.compContinuousCLM_apply,
        ContDiffMapSupportedIn.structureMapCLM_top_apply,compactTestIntegral]
      rfl
    _ = ∫ y in L, iteratedFDeriv ℝ (i : ℕ) (fun z => F (y,z)) (x : X) := hj
    _ = ∫ y in L, E (compactRestrictedJetMap K r
        (compactTestFamily K F hF hSupport y)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [E,compactRestrictedJetMap,ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
        BoundedContinuousFunction.evalCLM_apply,
        BoundedContinuousFunction.compContinuousCLM_apply,
        ContDiffMapSupportedIn.structureMapCLM_top_apply,compactTestFamily]
      rfl
    _ = _ := by convert! heval using 1

theorem distribution_compact_family_integral
    (Ω : Opens X) (T : 𝓓'(Ω,ℝ)) (K : Compacts X) (hKΩ : (K : Set X) ⊆ Ω)
    (F : Y × X → ℝ) (hF : ContDiff ℝ ∞ F)
    (hSupport : ∀ y x, x ∉ (K : Set X) → F (y,x) = 0)
    (L : Set Y) (hL : IsCompact L) :
    IntegrableOn (fun y =>
      T (TestFunction.ofSupportedIn hKΩ (compactTestFamily K F hF hSupport y))) L ∧
    T (TestFunction.ofSupportedIn hKΩ (compactTestIntegral K F hF hSupport L hL)) =
      ∫ y in L, T (TestFunction.ofSupportedIn hKΩ (compactTestFamily K F hF hSupport y)) := by
  obtain ⟨r,C,ℓ,_hC,_hNorm,hℓ⟩ :=
    exists_compact_distribution_restrictedJet_functional Ω T K hKΩ
  refine ⟨(distribution_compact_family_contDiff Ω T K hKΩ F hF hSupport).continuous.continuousOn.integrableOn_compact hL,?_⟩
  rw [← hℓ,compactRestrictedJetMap_integral K F hF hSupport L hL r]
  have hI : IntegrableOn (fun y =>
      compactRestrictedJetMap K r (compactTestFamily K F hF hSupport y)) L :=
    (compactRestrictedJetFamily_contDiff K F hF hSupport r).continuous.continuousOn.integrableOn_compact hL
  calc
    _ = ∫ y in L, ℓ (compactRestrictedJetMap K r (compactTestFamily K F hF hSupport y)) :=
      (ℓ.integral_comp_comm hI).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => hℓ _)


end WeightedCalderon.DistributionRegularity
end
