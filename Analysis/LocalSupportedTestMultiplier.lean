module

public import LocalNativeTestMultiplier
public import TensorTestJetBounds

/-! Genuine fixed-support CLM for a coefficient smooth only near that support,
with exact native action and DERIVED uniform finite-jet bound. The actual global
smooth germ is constructed once on the true compact set; no extension, stage
continuity or multiplier-jet certificate is supplied. AI author Codex
Codex AI; Mathlib supported bilinear CLM/Leibniz and the previously
attributed genuine compact-germ construction are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def localSupportedTestMultiplier
    (hn : 0 < n) (S : Opens E) (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E)) :
    𝓓_{K}(E,ℝ) →L[ℝ] 𝓓_{K}(E,ℝ) :=
  ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (Classical.choose_spec (exists_global_smooth_scalar_germ hn S K hKS w hw)).1

theorem localSupportedTestMultiplier_apply
    (hn : 0 < n) (S : Opens E) (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E)) (φ : 𝓓_{K}(E,ℝ)) (x : E) :
    localSupportedTestMultiplier hn S K hKS w hw φ x = φ x*w x := by
  let c := Classical.choose (exists_global_smooth_scalar_germ hn S K hKS w hw)
  have hc := Classical.choose_spec (exists_global_smooth_scalar_germ hn S K hKS w hw)
  change φ x*c x = φ x*w x
  by_cases hx : x ∈ (K : Set E)
  · have hcx : c x = w x := (hc.2 x hx).eq_of_nhds
    rw [hcx]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),zero_mul,zero_mul]

theorem localSupportedTestMultiplier_native
    (hn : 0 < n) (S : Opens E) (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E)) (φ : 𝓓_{K}(E,ℝ)) :
    TestFunction.ofSupportedIn hKS (localSupportedTestMultiplier hn S K hKS w hw φ) =
      localNativeTestMultiplier hn S w hw (TestFunction.ofSupportedIn hKS φ) := by
  ext x
  change localSupportedTestMultiplier hn S K hKS w hw φ x = _
  rw [localNativeTestMultiplier_apply]
  exact localSupportedTestMultiplier_apply hn S K hKS w hw φ x

theorem exists_localSupportedTestMultiplier_jet_bound
    (hn : 0 < n) (S : Opens E) (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓓_{K}(E,ℝ)) (M : ℝ), 0 ≤ M →
      (∀ j ≤ r, ∀ x ∈ (K : Set E), ‖iteratedFDeriv ℝ j (φ : E → ℝ) x‖ ≤ M) →
      ∀ i ≤ r, ∀ x ∈ (K : Set E),
        ‖iteratedFDeriv ℝ i (localSupportedTestMultiplier hn S K hKS w hw φ : E → ℝ) x‖ ≤ C*M := by
  let c := Classical.choose (exists_global_smooth_scalar_germ hn S K hKS w hw)
  have hc := Classical.choose_spec (exists_global_smooth_scalar_germ hn S K hKS w hw)
  choose C hC hbound using (fun i : Fin (r+1) =>
    exists_compact_product_jet_bound_general (K : Set E) K.isCompact c hc.1 i)
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro φ M hM hjet i hi x hx
  let j : Fin (r+1) := ⟨i,by omega⟩
  have he : (localSupportedTestMultiplier hn S K hKS w hw φ : E → ℝ) =
      fun y => c y*φ y := by
    funext y
    change φ y*c y = c y*φ y
    ring
  rw [he]
  have hb := hbound j φ φ.contDiff M hM x hx (fun k hk => hjet k (hk.trans hi) x hx)
  exact hb.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ j)) hM)

end WeightedCalderon.DistributionRegularity
end
