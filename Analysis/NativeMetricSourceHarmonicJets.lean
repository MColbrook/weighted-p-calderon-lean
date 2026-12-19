module

public import NativeMetricSourceSecondJets

/-! Actual compact-source second jets lie in the ORIGINAL metric harmonic hyperplane when the observation point is outside support. The source PDE and true support vanishing discharge harmonicity; no harmonic-jet certificate. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open CalderonN
open scoped ENNReal Sobolev ContDiff Distributions
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_native_metric_cap_harmonic_secondJet_CLM
    (S : Opens (EuclideanSpace ℝ (Fin (m+1)))) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set (EuclideanSpace ℝ (Fin (m+1)))) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (H : Compacts (EuclideanSpace ℝ (Fin (m+1)))) (hHS : (H : Set (EuclideanSpace ℝ (Fin (m+1)))) ⊆ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (q : EuclideanSpace ℝ (Fin (m+1))) (hq : q ∈ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (hqH : q ∉ (H : Set Y)) :
    ∃ J : 𝓓_{H}(Y,ℝ) →L[ℝ] CalderonPatch.ScalarSecondJet (m+1),
      (∀ f, J f = CalderonPatch.smoothSecondJet S.isOpen hq
        (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT (TestFunction.ofSupportedIn hHS f))
        (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) ∧
      (∀ f, CalderonPatch.laplaceOnSecondJet g q (J f) = 0) := by
  obtain ⟨J,hJ⟩ := exists_native_metric_green_source_secondJet_CLM S g hg T hT H hHS q hq
  refine ⟨J,hJ,?_⟩
  intro f
  rw [hJ,CalderonPatch.smoothSecondJet_laplace]
  have hf0 : f q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hqH (f.tsupport_subset h))
  have hp := nativeMetricGreenSourcePotential_poisson (Nat.succ_pos m) S g hg T hT
    (TestFunction.ofSupportedIn hHS f) q hq
  change -laplace g (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
    (TestFunction.ofSupportedIn hHS f)) q = f q at hp
  rw [hf0] at hp
  exact neg_eq_zero.mp hp

end WeightedCalderon.DistributionRegularity
end
