module

public import NativeMetricSourceFamily
public import Proof.CalderonPatch.PointwiseSmoothFamilyJets

/-! Actual point and symmetric full second-jet CLMs of the SAME constructed native Green source potentials. Genuine source continuity, actual smoothness and pinned finite-jet calculus derive the map; no source-jet certificate. Codex AI; OpenAICalderon BSD-3-Clause PointwiseSmoothFamilyJets reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open CalderonN
open scoped ENNReal Sobolev ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_native_metric_green_source_point_CLM
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (H : Compacts E) (hHS : (H : Set E) ⊆ (S : Set E))
    (q : E) (hq : q ∈ (S : Set E)) :
    ∃ J : 𝓓_{H}(E,ℝ) →L[ℝ] ℝ, ∀ f : 𝓓_{H}(E,ℝ),
      J f = nativeMetricGreenSourcePotential hn S g hg T hT (TestFunction.ofSupportedIn hHS f) q := by
  obtain ⟨J,hJ⟩ := exists_native_metric_green_global_source_classical_word_CLM
    hn S g hg T hT H hHS [] q hq
  refine ⟨J,?_⟩
  intro f
  simpa only [PDE.iteratedPartialDeriv] using hJ f
    (nativeMetricGreenSourcePotential hn S g hg T hT (TestFunction.ofSupportedIn hHS f))
    (nativeMetricGreenSourcePotential_smooth hn S g hg T hT _)
    (nativeMetricGreenSourcePotential_reading hn S g hg T hT _)

theorem exists_native_metric_green_source_secondJet_CLM
    {m : ℕ}
    (S : Opens (EuclideanSpace ℝ (Fin (m+1)))) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set (EuclideanSpace ℝ (Fin (m+1)))) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (H : Compacts (EuclideanSpace ℝ (Fin (m+1)))) (hHS : (H : Set (EuclideanSpace ℝ (Fin (m+1)))) ⊆ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (q : EuclideanSpace ℝ (Fin (m+1))) (hq : q ∈ (S : Set (EuclideanSpace ℝ (Fin (m+1))))) :
    ∃ J : 𝓓_{H}(EuclideanSpace ℝ (Fin (m+1)),ℝ) →L[ℝ] CalderonPatch.ScalarSecondJet (m+1),
      ∀ f, J f = CalderonPatch.smoothSecondJet S.isOpen hq
        (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT (TestFunction.ofSupportedIn hHS f))
        (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _) := by
  exact CalderonPatch.exists_secondJetEvaluation S.isOpen
    (fun f => nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
      (TestFunction.ofSupportedIn hHS f))
    (fun f => nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)
    (fun x hx => exists_native_metric_green_source_point_CLM (Nat.succ_pos m) S g hg T hT H hHS x hx) hq

end WeightedCalderon.DistributionRegularity
end
