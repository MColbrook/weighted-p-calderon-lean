module
public import SmoothKernelSmoothingSymbol
public import MixedJointJetReconstruction
public import PhysicalRealImaginaryPair
public import PhysicalAngularMixedJetReadout

/-! Ordinary mixed-jet estimates for genuine smoothing symbols.
Codex AI. This uses standard iterated Frechet
derivatives, the attributed actual product-jet reconstruction, and Mathlib
continuous linear postcomposition; no symbol seminorm is assumed beyond
the actual S-minus-infinity definition. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OscillatoryKernel
open Set CalderonN CalderonPaper
open WeightedCalderon.DistributionRegularity WeightedCalderon.GreenSource
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E V W : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_angularMixedJet_postcomp_le
    (f : P × E → V) (hf : ContDiff ℝ ∞ f) (L : V →L[ℝ] W)
    (j l : ℕ) (p : P) (ξ : E) :
    ‖angularMixedJet j l (fun p ξ => L (f (p,ξ))) p ξ‖ ≤
      ‖ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin l => E) V W L‖ *
      ‖angularMixedJet j l (fun p ξ => f (p,ξ)) p ξ‖ := by
  let T : (E [×l]→L[ℝ] V) →L[ℝ] (E [×l]→L[ℝ] W) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin l => E) V W L
  let F (p : P) := iteratedFDeriv ℝ l (fun ξ : E => f (p,ξ)) ξ
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_iteratedFDeriv_slice_right hf l).comp
      (contDiff_id.prodMk contDiff_const)
  have he : (fun p : P => iteratedFDeriv ℝ l
      (fun ξ : E => L (f (p,ξ))) ξ) = T ∘ F := by
    funext p
    exact L.iteratedFDeriv_comp_left
      (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt (by simp)
  change ‖iteratedFDeriv ℝ j
    (fun p : P => iteratedFDeriv ℝ l (fun ξ : E => L (f (p,ξ))) ξ) p‖ ≤ _
  rw [he]
  have hTyped : ‖iteratedFDeriv ℝ j (T ∘ F) p‖ ≤
      ‖T‖ * ‖iteratedFDeriv ℝ j F p‖ :=
    T.norm_iteratedFDeriv_comp_left
      (show ContDiffAt ℝ (j : ℕ∞ω) F p from
        hF.contDiffAt.of_le (by simp)) le_rfl
  exact hTyped

end WeightedCalderon.OscillatoryKernel
