module
public import SourceExtension
public import PhysicalLayerCollarTube

/-! Actual input/output plateaus equal to one near ANY compact part of
the true normal face, and an actual compact signed normal tube.
All cutoffs precede every frequency and Schwartz input.
Codex AI; attributed compact cutoff and signed collar-tube proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace CalderonN CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions
set_option autoImplicit false
variable {n : ℕ}

theorem exists_actual_physical_DN_chart_localizers
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (Y : Set (X n)) (hY : IsCompact Y)
    (hYFace : Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source}) :
    ∃ (σ : X n → ℝ) (V : Set (X n))
      (η : ContDiffBump (0:ℝ)) (χf : ContDiffBump (0:X n)),
      ContDiff ℝ ∞ σ ∧ HasCompactSupport σ ∧
      tsupport σ⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
      IsOpen V ∧ Y⊆V ∧ V⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
      (∀ y∈V,σ y=1) ∧
      tsupport (fun y => (σ y:ℂ)) ×ˢ Icc (-η.rOut) η.rOut⊆
        signedLayerCoordinates ⁻¹' E.source ∧
      χf.rOut<(1/2:ℝ) := by
  have hFace : IsOpen {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} :=
    E.open_source.preimage
      (signedLayerCoordinates.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨σ,V,hσ,hσc,hσFace,hV,hYV,hVFace,hOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact Y _ hY hFace hYFace
  obtain ⟨η,hTube,_⟩ := exists_physical_signed_layer_collar_bump
    E.open_source hσc (fun y hy => hσFace hy)
  let χf : ContDiffBump (0:X n) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  refine ⟨σ,V,η,χf,hσ,hσc,hσFace,hV,hYV,hVFace,hOne,?_,by norm_num [χf]⟩
  exact (Set.prod_mono
    (tsupport_comp_subset (g := fun t : ℝ => (t:ℂ)) (by simp) σ)
    (subset_refl _)).trans hTube

end WeightedCalderon.GreenSource
