module

public import LocalGreenSourceTranslation
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Genuine continuous fixed-support test translations. The actual compact
carriers and bundled tests are reused from LocalGreenSourceTranslation
(Codex AI). Continuity is derived from Mathlib's
supported-seminorm topology and exact translation of EVERY derivative,
with constant one. No test transport or continuity certificate.
New assembly Codex AI; reused Mathlib Apache-2.0. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

def translateSourceTestCLM (c : Y) (K : Compacts Y) :
    𝓓_{K}(Y,ℝ) →L[ℝ] 𝓓_{translatedSourceCompact c K}(Y,ℝ) :=
  ContDiffMapSupportedIn.mkCLM (𝕜 := ℝ)
    (fun (f : 𝓓_{K}(Y,ℝ)) x => f (c+x))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun f => f.contDiff.comp (contDiff_const.add contDiff_id))
    (fun f => (translateSourceTest c K f).zero_on_compl)
    (fun i _ => by
      refine ⟨{i},1,by norm_num,?_⟩
      intro f x _hx
      simp only [Finset.sup_singleton,one_mul]
      rw [iteratedFDeriv_comp_add_left]
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)

theorem translateSourceTestCLM_eq (c : Y) (K : Compacts Y)
    (f : 𝓓_{K}(Y,ℝ)) :
    translateSourceTestCLM c K f = translateSourceTest c K f := by
  ext x
  rfl

def untranslateSourceTestCLM (c : Y) (K : Compacts Y) :
    𝓓_{translatedSourceCompact c K}(Y,ℝ) →L[ℝ] 𝓓_{K}(Y,ℝ) :=
  ContDiffMapSupportedIn.mkCLM (𝕜 := ℝ)
    (fun (f : 𝓓_{translatedSourceCompact c K}(Y,ℝ)) x =>
      f ((Homeomorph.addLeft c).symm x))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun f => f.contDiff.comp (contDiff_const.add contDiff_id))
    (fun f => (untranslateSourceTest c K f).zero_on_compl)
    (fun i _ => by
      refine ⟨{i},1,by norm_num,?_⟩
      intro f x _hx
      simp only [Finset.sup_singleton,one_mul]
      change ‖iteratedFDeriv ℝ i (fun y => f (-c+y)) x‖ ≤ _
      rw [iteratedFDeriv_comp_add_left]
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)

theorem untranslateSourceTestCLM_eq (c : Y) (K : Compacts Y)
    (f : 𝓓_{translatedSourceCompact c K}(Y,ℝ)) :
    untranslateSourceTestCLM c K f = untranslateSourceTest c K f := by
  ext x
  rfl

end WeightedCalderon.GreenSource
end
