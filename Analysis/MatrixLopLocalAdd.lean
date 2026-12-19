module

public import SmoothCompactFunctionGerm

/-! Actual global and local additivity of the literal matrix divergence
operator. The local statement uses constructed genuine compact smooth germs
near the point; no ambient smoothness of the original readings is assumed.
Codex AI, Mathlib finite-sum algebra and attributed CalderonN
pd_add/Lop expansion/germ locality, with existing BSD/Apache notices. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions Topology
open CalderonN CalderonN.Elliptic CalderonN.Elliptic.CutoffCommutator
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem matrix_Lop_add_global
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    Lop a (f+g) x = Lop a f x + Lop a g x := by
  have hfirst (j : Fin n) : pd j (fun y => f y + g y) = fun y => pd j f y + pd j g y := by
    funext y
    exact pd_add hf hg y
  change Lop a (fun y => f y + g y) x = Lop a f x + Lop a g x
  rw [Lop_expand a ha (hf.add hg),Lop_expand a ha hf,Lop_expand a ha hg]
  simp_rw [hfirst,pd_add (contDiff_pd hf) (contDiff_pd hg)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem matrix_Lop_add_on
    (S : Set E) (hS : IsOpen S)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (f g : E → ℝ) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (x : E) (hx : x ∈ S) :
    Lop a (f+g) x = Lop a f x + Lop a g x := by
  obtain ⟨F,hF⟩ := exists_global_compact_smooth_function_germ
    S {x} hS isCompact_singleton (singleton_subset_iff.mpr hx) f hf
  obtain ⟨G,hG⟩ := exists_global_compact_smooth_function_germ
    S {x} hS isCompact_singleton (singleton_subset_iff.mpr hx) g hg
  have hFx := hF x (mem_singleton x)
  have hGx := hG x (mem_singleton x)
  calc
    _ = Lop a ((F : E → ℝ)+(G : E → ℝ)) x :=
      Lop_congr_of_eventuallyEq a (hFx.add hGx).symm
    _ = Lop a F x + Lop a G x :=
      matrix_Lop_add_global a ha F G F.contDiff G.contDiff x
    _ = _ := by
      rw [Lop_congr_of_eventuallyEq a hFx,Lop_congr_of_eventuallyEq a hGx]

end WeightedCalderon.DistributionRegularity
end
