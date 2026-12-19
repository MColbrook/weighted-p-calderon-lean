module

public import NativeMetricSourceSecondJets
public import Proof.CalderonPatch.PointLaplaceOrder
public import Proof.CalderonPatch.SourceJetRange

/-! True compact-Laplace inverse and continuous transposed second jets of the ACTUAL native distribution source potential. Exact sign/density and SAME compact tests; no column L1, GreenGerm, inverse/regularity certificate. Codex AI; adapts separately root-authored MetricGreenCompactInverse algebra and pinned BSD-3-Clause OpenAICalderon jet calculus. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem native_metric_compactLaplace_eq_negative_test
    (S : Opens (EuclideanSpace ℝ (Fin (m+1)))) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set (EuclideanSpace ℝ (Fin (m+1)))) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (H : Compacts (EuclideanSpace ℝ (Fin (m+1)))) (hHS : (H : Set (EuclideanSpace ℝ (Fin (m+1)))) ⊆ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (f : 𝓓_{H}(Y,ℝ)) :
    TestFunction.ofSupportedIn hHS (CalderonPatch.compactLaplace S.isOpen hHS hg f) =
      nativeMetricNegativeTestCLM (Nat.succ_pos m) S g hg
        (-(TestFunction.ofSupportedIn hHS f)) := by
  rw [map_neg]
  ext x
  change laplace g f x = -(nativeMetricNegativeTestCLM (Nat.succ_pos m) S g hg
    (TestFunction.ofSupportedIn hHS f) x)
  rw [nativeMetricNegativeTestCLM_apply,neg_neg]
  rfl

theorem native_metric_source_compactLaplace_inverse
    (S : Opens (EuclideanSpace ℝ (Fin (m+1)))) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set (EuclideanSpace ℝ (Fin (m+1)))) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (H : Compacts (EuclideanSpace ℝ (Fin (m+1)))) (hHS : (H : Set (EuclideanSpace ℝ (Fin (m+1)))) ⊆ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))
    (f : 𝓓_{H}(Y,ℝ)) :
    EqOn (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
      (TestFunction.ofSupportedIn hHS (CalderonPatch.compactLaplace S.isOpen hHS hg f)))
      (fun x => -f x) (S : Set Y) := by
  rw [native_metric_compactLaplace_eq_negative_test S g hg T hT H hHS f]
  exact nativeMetricGreenSourcePotential_compact_inverse
    (Nat.succ_pos m) S g hg T hT hSym (-(TestFunction.ofSupportedIn hHS f))

theorem native_metric_source_secondJet_compactLaplace
    (S : Opens (EuclideanSpace ℝ (Fin (m+1)))) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set (EuclideanSpace ℝ (Fin (m+1)))) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (H : Compacts (EuclideanSpace ℝ (Fin (m+1)))) (hHS : (H : Set (EuclideanSpace ℝ (Fin (m+1)))) ⊆ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))
    (h0 : (0 : Y) ∈ (S : Set Y))
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) (f : 𝓓_{H}(Y,ℝ)) :
    -D (CalderonPatch.smoothSecondJet S.isOpen h0
      (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
        (TestFunction.ofSupportedIn hHS (CalderonPatch.compactLaplace S.isOpen hHS hg f)))
      (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) =
      D (CalderonPatch.compactSecondJet f) := by
  have heq := native_metric_source_compactLaplace_inverse S g hg T hT H hHS hSym f
  have hnear := Filter.mem_of_superset (S.isOpen.mem_nhds h0) (fun x hx => heq hx)
  have hneg : ContDiffOn ℝ ∞ (fun x => -f x) (S : Set Y) := f.contDiff.contDiffOn.neg
  rw [CalderonPatch.smoothSecondJet_congr_germ S.isOpen S.isOpen h0 h0
    (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _) hneg hnear]
  let a : CalderonPatch.openChartScalars (S : Set Y) := ⟨f,f.contDiff.contDiffOn⟩
  have hjet : CalderonPatch.smoothSecondJet S.isOpen h0 (fun x => -f x) hneg =
      -CalderonPatch.compactSecondJet f := by
    change CalderonPatch.smoothSecondJet S.isOpen h0
      ((-a : CalderonPatch.openChartScalars (S : Set Y)) : Y → ℝ)
      (-a : CalderonPatch.openChartScalars (S : Set Y)).property = _
    rw [← CalderonPatch.openChartSecondJet_apply S.isOpen h0 (-a),map_neg,
      CalderonPatch.openChartSecondJet_apply]
    rfl
  rw [hjet,map_neg,neg_neg]

theorem exists_native_metric_source_transposed_jet
    (S : Opens (EuclideanSpace ℝ (Fin (m+1)))) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set (EuclideanSpace ℝ (Fin (m+1)))) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (H : Compacts (EuclideanSpace ℝ (Fin (m+1)))) (hHS : (H : Set (EuclideanSpace ℝ (Fin (m+1)))) ⊆ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))
    (h0 : (0 : Y) ∈ (S : Set Y))
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) :
    ∃ W : 𝓓_{H}(Y,ℝ) →L[ℝ] ℝ,
      (∀ f, W f = -D (CalderonPatch.smoothSecondJet S.isOpen h0
        (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT (TestFunction.ofSupportedIn hHS f))
        (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _))) ∧
      ∀ f, W (CalderonPatch.compactLaplace S.isOpen hHS hg f) =
        D (CalderonPatch.compactSecondJet f) := by
  obtain ⟨J,hJ⟩ := exists_native_metric_green_source_secondJet_CLM S g hg T hT H hHS 0 h0
  let C : CalderonPatch.ScalarSecondJet (m+1) →L[ℝ] ℝ :=
    ⟨D,D.continuous_of_finiteDimensional⟩
  refine ⟨-C.comp J,?_,?_⟩
  · intro f
    change -D (J f) = _
    rw [hJ]
  · intro f
    change -D (J (CalderonPatch.compactLaplace S.isOpen hHS hg f)) = _
    rw [hJ]
    exact native_metric_source_secondJet_compactLaplace S g hg T hT H hHS hSym h0 D f

end WeightedCalderon.DistributionRegularity
end
