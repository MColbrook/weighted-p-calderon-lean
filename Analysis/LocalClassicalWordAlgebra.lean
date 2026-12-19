module

public import SmoothCompactFunctionGerm
public import PDE.FDeriv.PartialDeriv.Norm

/-! True local addition for ORIGINAL coordinate words, by constructed compact smooth germs and the genuine global derivative identity. Codex AI; root compact germ and pinned PDEAtlas calculus (Apache-2.0) reused. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace Filter
open scoped ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem iteratedPartialDeriv_add_on_of_contDiffOn
    (O : Opens E) (b : List (Fin n)) (f g : E → ℝ)
    (hf : ContDiffOn ℝ ∞ f (O : Set E))
    (hg : ContDiffOn ℝ ∞ g (O : Set E)) (x : E) (hx : x ∈ (O : Set E)) :
    PDE.iteratedPartialDeriv b (f+g) x =
      PDE.iteratedPartialDeriv b f x + PDE.iteratedPartialDeriv b g x := by
  obtain ⟨F,hF⟩ := exists_global_compact_smooth_function_germ
    (O : Set E) {x} O.isOpen isCompact_singleton (singleton_subset_iff.mpr hx) f hf
  obtain ⟨G,hG⟩ := exists_global_compact_smooth_function_germ
    (O : Set E) {x} O.isOpen isCompact_singleton (singleton_subset_iff.mpr hx) g hg
  have heF := hF x (mem_singleton x)
  have heG := hG x (mem_singleton x)
  have heFG : (F : E → ℝ)+(G : E → ℝ) =ᶠ[nhds x] f+g := heF.add heG
  calc
    _ = PDE.iteratedPartialDeriv b ((F : E → ℝ)+(G : E → ℝ)) x :=
      (heFG.iteratedPartialDeriv b).eq_of_nhds.symm
    _ = PDE.iteratedPartialDeriv b (F : E → ℝ) x +
        PDE.iteratedPartialDeriv b (G : E → ℝ) x :=
      congrFun (PDE.iteratedPartialDeriv_add_of_contDiff b
        (F.contDiff.of_le (by simp)) (G.contDiff.of_le (by simp))) x
    _ = _ := congrArg₂ (·+·)
      (heF.iteratedPartialDeriv b).eq_of_nhds
      (heG.iteratedPartialDeriv b).eq_of_nhds

end WeightedCalderon.DistributionRegularity
end
