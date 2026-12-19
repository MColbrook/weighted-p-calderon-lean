module

public import NativeMetricJetPointSupport
public import NativeMetricSourceHarmonicJets
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Actual canonical native compact-source second jets have range exactly the original harmonic second-jet hyperplane at coordinate 0. Genuine source PDE gives inclusion; constructed point-supported annihilator inverses and pinned elliptic order give equality. Dimension two retained; no source smoothness, inverse, range, column L1 or GreenGerm premise. New AI assembly Codex AI adapts root MetricKernelSecondJetRange, attributed to root, with pinned OpenAICalderon BSD-3-Clause PointLaplaceOrder reused. -/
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


theorem exists_native_metric_cap_full_secondJet_range
    (hn : 2 ≤ m+1)
    (S : Opens Y) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : Y × Y → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set Y)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (hConn : IsConnected (S : Set Y)) (h0 : (0 : Y) ∈ (S : Set Y))
    (Kcap Kobs : Compacts Y)
    (hKcapS : (Kcap : Set Y) ⊆ (S : Set Y))
    (hKobsS : (Kobs : Set Y) ⊆ (S : Set Y))
    (hKobs0 : (Kobs : Set Y) ∈ 𝓝 0)
    (h0Kcap : (0 : Y) ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y)) :
    ∃ J : 𝓓_{Kcap}(Y,ℝ) →L[ℝ] CalderonPatch.ScalarSecondJet (m+1),
      (∀ f, J f = CalderonPatch.smoothSecondJet S.isOpen h0
        (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
          (TestFunction.ofSupportedIn hKcapS f))
        (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) ∧
      J.toLinearMap.range = (CalderonPatch.laplaceOnSecondJet g 0).ker := by
  obtain ⟨J,hJ,hH⟩ := exists_native_metric_cap_harmonic_secondJet_CLM
    S g hg T hT Kcap hKcapS 0 h0 h0Kcap
  refine ⟨J,hJ,?_⟩
  apply CalderonPatch.range_sourceSecondJet_of_pointSupported_inverses
    S.isOpen hKobsS hKobs0 hg J.toLinearMap
  · exact hH
  · intro D hAnn
    exact exists_native_metric_cap_annihilator_pointSupported_inverse
      hn S g hg T hT hSym G hG hToff hConn h0
      Kcap Kobs hKcapS hKobsS h0Kcap hV hVne hVKcap D
      (fun f => by rw [← hJ f]; exact hAnn f)

end WeightedCalderon.DistributionRegularity
end
