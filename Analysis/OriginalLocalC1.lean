module

public import OriginalContinuousGradient
public import OriginalLocalH1
public import PDE.Elliptic.Regularity.Interior.Schauder.Reconstruction.HigherOrder

/-!
# Genuine local C1 original weak representatives for p at least two

The original H1 graph is constructed by the proved original-solution
identification. Its weak gradient is identified with the continuous limit
of actual capped PDE gradients. The pinned PDEAtlas weak-gradient
reconstruction theorem then constructs the scalar C1 representative and
its literal Frechet derivative. No original C1 or gradient-continuity
premise is introduced. This is interior regularity only.
Reuse: PDEAtlas Apache2.0 weak-to-classical gradient reconstruction.
New source assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem original_weak_solution_has_local_C1_representative_of_two_le {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp2 : 2 ≤ p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (z : Space n) (r : ℝ) (hr : 0 < r) (hKΩ : closedBall z r ⊆ D.carrier) :
    ∃ s : ℝ,0 < s ∧ s ≤ r ∧ ∃ (v : Space n → ℝ) (G : Space n → Space n),
      Continuous v ∧ Continuous G ∧ ContDiffOn ℝ 1 v (ball z s) ∧
      v =ᵐ[volume.restrict (ball z s)] u ∧ G =ᵐ[volume.restrict (ball z s)] g ∧
      ∀ x ∈ ball z s,HasFDerivAt v (innerSL ℝ (G x)) x := by
  have hp : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  obtain ⟨s,hs,hsr,G,hG,hGa⟩ :=
    original_weak_gradient_has_local_continuous_representative_of_two_le
      D hn p hp2 γ hγ f hf u g hu ht z r hr hKΩ
  obtain ⟨W,hWbase,hWgrad⟩ := original_weak_solution_has_local_H1_graph
    D hn p hp γ hγ f hf u g hu ht z s hs
      ((closedBall_subset_closedBall hsr).trans hKΩ)
  have hCoord (i : Fin n) : (fun x => G x i) =ᵐ[volume.restrict (ball z s)]
      wkpCoordinateCLM (singleDerivIndex n i) W := by
    filter_upwards [hGa,hWgrad,wkpGradientCLM_apply_ae W] with x hxG hxW hxrow
    exact (congrArg (fun q : Space n => q i) (hxG.trans hxW.symm)).trans (hxrow i)
  obtain ⟨v,hv,hvC,hva,hvd⟩ := exists_contDiffOn_representative_of_wkpCoordinate_ae_eq
    0 W hG hs Subset.rfl (contDiffOn_zero.mpr hG.continuousOn) hCoord
  have hSmall : ball z (s/4) ⊆ ball z s := ball_subset_ball (by linarith)
  refine ⟨s/4,by positivity,by linarith,v,G,hv,hG,by simpa using hvC,
    hva.trans (hWbase.filter_mono (ae_mono (domainMeasure_le hSmall))),
    hGa.filter_mono (ae_mono (Measure.restrict_mono hSmall le_rfl)),hvd⟩


end WeightedCalderon.CriticalRegularity
