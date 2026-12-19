module

public import LocalSupportedTestMultiplier
public import UniformTensorJetBounds
public import UniformDistributionCutoffError

/-! True uniform finite-order budgets for density-multiplied/restricted projected distributions. The original product distribution continuity and actual compact multiplier jet estimates construct all constants before varying both test factors. Codex AI; separately root-authored UniformTensorJetBounds reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_uniform_multiplied_tensor_projection_finite_order_bound
    (hn : 0 < n) (S U Ω : Opens E) (hΩS : Ω ≤ S)
    (T : 𝓓'(nativeProductDomain S U,ℝ))
    (K : Compacts E) (hKΩ : (K : Set E) ⊆ (Ω : Set E))
    (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓓_{L}(E,ℝ),
      nativeFiniteOrderBound Ω K hKΩ r
        (((nativeTensorProjection S U T (TestFunction.ofSupportedIn hLU f)).comp
          (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ))).comp
          (localNativeTestMultiplier hn Ω w hw))
        (C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f)) := by
  obtain ⟨r,C,hC,hbound⟩ := exists_uniform_native_tensor_projection_finite_order_bound
    S U T K (hKΩ.trans hΩS) L hLU
  obtain ⟨D,hD,hjet⟩ := exists_localSupportedTestMultiplier_jet_bound hn Ω K hKΩ w hw r
  refine ⟨r,C*D,mul_nonneg hC hD,?_⟩
  intro f φ M hM hφ
  change ‖nativeTensorProjection S U T (TestFunction.ofSupportedIn hLU f)
    (TestFunction.monoCLM ℝ
      (localNativeTestMultiplier hn Ω w hw (TestFunction.ofSupportedIn hKΩ φ)))‖ ≤ _
  rw [← localSupportedTestMultiplier_native hn Ω K hKΩ w hw φ,
    ← enlargeNativeTest_eq_monoCLM hΩS]
  have he : enlargeNativeTest hΩS
      (TestFunction.ofSupportedIn hKΩ
        (localSupportedTestMultiplier hn Ω K hKΩ w hw φ)) =
      TestFunction.ofSupportedIn (hKΩ.trans hΩS)
        (localSupportedTestMultiplier hn Ω K hKΩ w hw φ) := by
    ext x
    rfl
  rw [he]
  have hb := hbound f (localSupportedTestMultiplier hn Ω K hKΩ w hw φ)
    (D*M) (mul_nonneg hD hM) (hjet φ M hM hφ)
  calc
    _ ≤ (C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f))*(D*M) := hb
    _ = _ := by ring

end WeightedCalderon.DistributionRegularity
end
