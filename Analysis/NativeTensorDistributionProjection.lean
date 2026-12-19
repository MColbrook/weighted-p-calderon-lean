module

public import NativeTensorDistributionBounds

/-! Project an ARBITRARY genuine native distribution on a product open set
against an actual compact smooth pole test. The result is a genuine native
distribution: fixed-stage continuity is DERIVED from actual compact finite
order and true tensor jet bounds, then the native LF universal property is
used. No projection/continuity, L1 column or Green regularity certificate.
AI-author Codex AI; Mathlib supported seminorm topology,
mkCLMtoNormedSpace and TestFunction.limitCLM are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeTensorProjectionStage
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E)) (f : 𝓓(U,ℝ)) :
    𝓓_{K}(E,ℝ) →L[ℝ] ℝ := by
  refine ContDiffMapSupportedIn.mkCLMtoNormedSpace (𝕜 := ℝ)
    (fun φ => T (nativeTensorTest S U (TestFunction.ofSupportedIn hKS φ) f)) ?_ ?_
    (exists_native_tensor_projection_stage_bound S U T K hKS f)
  · intro φ ψ
    have he : TestFunction.ofSupportedIn hKS (φ+ψ) =
        TestFunction.ofSupportedIn hKS φ + TestFunction.ofSupportedIn hKS ψ := by
      ext x
      rfl
    rw [he,nativeTensorTest_add_left,map_add]
  · intro c φ
    have he : TestFunction.ofSupportedIn hKS (c • φ) =
        c • TestFunction.ofSupportedIn hKS φ := by
      ext x
      rfl
    rw [he,nativeTensorTest_smul_left,map_smul]

theorem nativeTensorProjectionStage_apply
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (f : 𝓓(U,ℝ)) (φ : 𝓓_{K}(E,ℝ)) :
    nativeTensorProjectionStage S U T K hKS f φ =
      T (nativeTensorTest S U (TestFunction.ofSupportedIn hKS φ) f) := rfl

def nativeTensorProjection
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (f : 𝓓(U,ℝ)) : 𝓓'(S,ℝ) :=
  TestFunction.limitCLM ℝ (fun φ => T (nativeTensorTest S U φ f))
    (fun K hKS => nativeTensorProjectionStage S U T K hKS f)
    (fun _ _ _ => rfl)

theorem nativeTensorProjection_apply
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (f : 𝓓(U,ℝ)) (φ : 𝓓(S,ℝ)) :
    nativeTensorProjection S U T f φ = T (nativeTensorTest S U φ f) := rfl

theorem nativeTensorProjection_add_pole_test
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (f g : 𝓓(U,ℝ)) :
    nativeTensorProjection S U T (f+g) =
      nativeTensorProjection S U T f + nativeTensorProjection S U T g := by
  ext φ
  change T (nativeTensorTest S U φ (f+g)) =
    T (nativeTensorTest S U φ f) + T (nativeTensorTest S U φ g)
  have he : nativeTensorTest S U φ (f+g) =
      nativeTensorTest S U φ f + nativeTensorTest S U φ g := by
    ext z
    change φ z.1*(f z.2+g z.2) = φ z.1*f z.2+φ z.1*g z.2
    ring
  rw [he,map_add]

theorem nativeTensorProjection_smul_pole_test
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (c : ℝ) (f : 𝓓(U,ℝ)) :
    nativeTensorProjection S U T (c • f) = c • nativeTensorProjection S U T f := by
  ext φ
  change T (nativeTensorTest S U φ (c • f)) = c • T (nativeTensorTest S U φ f)
  have he : nativeTensorTest S U φ (c • f) = c • nativeTensorTest S U φ f := by
    ext z
    change φ z.1*(c*f z.2) = c*(φ z.1*f z.2)
    ring
  rw [he,map_smul]

end WeightedCalderon.DistributionRegularity
end
