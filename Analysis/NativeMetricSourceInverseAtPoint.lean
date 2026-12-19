module

public import NativeMetricCompactLaplaceInverse
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Actual continuous transposed inverse of ANY source second-jet functional at ANY observation point q. The genuine compact-Laplace inverse action and actual full source jet CLM give W(Delta phi)=D(actual jet(phi,q)), with the true sign. No translation, source continuity, inverse, column L1 or GreenGerm is supplied. Codex AI; earlier actual native family/jet/inverse proofs reused, with pinned OpenAICalderon BSD-3-Clause finite-jet linearity and Mathlib Apache-2.0 CLMs. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))


theorem native_metric_source_secondJet_compactLaplace_at_point
    (S : Opens Y) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))

    (H : Compacts Y) (hHS : (H : Set Y) ⊆ (S : Set Y))
    (q : Y) (hq : q ∈ (S : Set Y))
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) (f : 𝓓_{H}(Y,ℝ)) :
    -D (CalderonPatch.smoothSecondJet S.isOpen hq
      (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
        (TestFunction.ofSupportedIn hHS (CalderonPatch.compactLaplace S.isOpen hHS hg f)))
      (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) =
      D (CalderonPatch.smoothSecondJet S.isOpen hq (f : Y → ℝ) f.contDiff.contDiffOn) := by
  have heq := native_metric_source_compactLaplace_inverse S g hg T hT H hHS hSym f
  have hnear := Filter.mem_of_superset (S.isOpen.mem_nhds hq) (fun x hx => heq hx)
  have hneg : ContDiffOn ℝ ∞ (fun x => -f x) (S : Set Y) := f.contDiff.contDiffOn.neg
  rw [CalderonPatch.smoothSecondJet_congr_germ S.isOpen S.isOpen hq hq
    (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _) hneg hnear]
  let a : CalderonPatch.openChartScalars (S : Set Y) := ⟨f,f.contDiff.contDiffOn⟩
  have hjet : CalderonPatch.smoothSecondJet S.isOpen hq (fun x => -f x) hneg =
      -CalderonPatch.smoothSecondJet S.isOpen hq (f : Y → ℝ) f.contDiff.contDiffOn := by
    change CalderonPatch.smoothSecondJet S.isOpen hq
      ((-a : CalderonPatch.openChartScalars (S : Set Y)) : Y → ℝ)
      (-a : CalderonPatch.openChartScalars (S : Set Y)).property = _
    rw [← CalderonPatch.openChartSecondJet_apply S.isOpen hq (-a),map_neg,
      CalderonPatch.openChartSecondJet_apply]
  rw [hjet,map_neg,neg_neg]

theorem exists_native_metric_source_transposed_jet_at_point
    (S : Opens Y) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))

    (H : Compacts Y) (hHS : (H : Set Y) ⊆ (S : Set Y))
    (q : Y) (hq : q ∈ (S : Set Y))
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) :
    ∃ W : 𝓓_{H}(Y,ℝ) →L[ℝ] ℝ,
      (∀ f, W f = -D (CalderonPatch.smoothSecondJet S.isOpen hq
        (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
          (TestFunction.ofSupportedIn hHS f))
        (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _))) ∧
      ∀ f, W (CalderonPatch.compactLaplace S.isOpen hHS hg f) =
        D (CalderonPatch.smoothSecondJet S.isOpen hq (f : Y → ℝ) f.contDiff.contDiffOn) := by
  obtain ⟨J,hJ⟩ := exists_native_metric_green_source_secondJet_CLM S g hg T hT H hHS q hq
  let C : CalderonPatch.ScalarSecondJet (m+1) →L[ℝ] ℝ :=
    ⟨D,D.continuous_of_finiteDimensional⟩
  refine ⟨-C.comp J,?_,?_⟩
  · intro f
    change -D (J f) = _
    rw [hJ]
  · intro f
    change -D (J (CalderonPatch.compactLaplace S.isOpen hHS hg f)) = _
    rw [hJ]
    exact native_metric_source_secondJet_compactLaplace_at_point
      S g hg T hT hSym H hHS q hq D f

end WeightedCalderon.DistributionRegularity
end
