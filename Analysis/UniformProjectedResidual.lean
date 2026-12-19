module

public import UniformMultipliedTensorProjection
public import UniformFunctionDistributionSource

/-! True uniform finite-order budget for the actual projected distribution minus a genuine L2 source CLM reading. Both summand budgets are derived; no residual bound certificate is assumed. The separate PDE law is still needed to assert harmonicity. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace.GraphSpace
open scoped ContDiff Distributions Sobolev
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def restrictedMultipliedTensorProjection
    (hn : 0 < n) (S U Ω : Opens E) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E)) (f : 𝓓(U,ℝ)) : 𝓓'(Ω,ℝ) := by
  let Q := ((nativeTensorProjection S U T f).comp
    (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ))).comp
      (localNativeTestMultiplier hn Ω w hw)
  exact { toLinearMap := Q.toLinearMap, cont := Q.continuous }

theorem exists_uniform_projected_residual_finite_order_bound
    (hn : 0 < n) (S U Ω : Opens E) (hΩS : Ω ≤ S)
    (hΩb : Bornology.IsBounded (Ω : Set E))
    (T : 𝓓'(nativeProductDomain S U,ℝ))
    (K : Compacts E) (hKΩ : (K : Set E) ⊆ (Ω : Set E))
    (L : Compacts E) (hLU : (L : Set E) ⊆ (U : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E))
    (B : 𝓓_{L}(E,ℝ) →L[ℝ] DerivLp n 2 (Ω : Set E)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓓_{L}(E,ℝ),
      nativeFiniteOrderBound Ω K hKΩ r
        (restrictedMultipliedTensorProjection hn S U Ω T w hw
          (TestFunction.ofSupportedIn hLU f) -
          Distribution.ofFun Ω (B f : E → ℝ) (volume.restrict (Ω : Set E)) ⊤)
        (C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f)) := by
  obtain ⟨s,C,hC,hT⟩ := exists_uniform_multiplied_tensor_projection_finite_order_bound
    hn S U Ω hΩS T K hKΩ L hLU w hw
  obtain ⟨t,D,hD,hB⟩ := exists_uniform_function_distribution_source_finite_order_bound
    Ω hΩb K hKΩ L B
  let r := max s t
  refine ⟨r,C+D,add_nonneg hC hD,?_⟩
  intro f φ M hM hφ
  have ht := hT f φ M hM (fun i hi x hx => hφ i (hi.trans (le_max_left s t)) x hx)
  have hb := hB f φ M hM (fun i hi x hx => hφ i (hi.trans (le_max_right s t)) x hx)
  let X : 𝓓'(Ω,ℝ) := restrictedMultipliedTensorProjection hn S U Ω T w hw
    (TestFunction.ofSupportedIn hLU f)
  let Y := Distribution.ofFun Ω (B f : E → ℝ) (volume.restrict (Ω : Set E)) ⊤
  let N := (((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f)
  let ψ := TestFunction.ofSupportedIn hKΩ φ
  have ht' : ‖X ψ‖ ≤ (C*N)*M := ht.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (supportedTest_order_seminorm_mono L (le_max_left s t) f) hC) hM)
  have hb' : ‖Y ψ‖ ≤ (D*N)*M := hb.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (supportedTest_order_seminorm_mono L (le_max_right s t) f) hD) hM)
  change ‖X ψ-Y ψ‖ ≤ (C+D)*N*M
  calc
    _ ≤ ‖X ψ‖+‖Y ψ‖ := norm_sub_le _ _
    _ ≤ (C*N)*M+(D*N)*M := add_le_add ht' hb'
    _ = _ := by ring

end WeightedCalderon.DistributionRegularity
end
