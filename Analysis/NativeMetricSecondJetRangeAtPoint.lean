module

public import NativeMetricJetPointSupportAtPoint
public import NativeMetricSourceHarmonicJets
public import PointLaplaceOrderAt
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Actual canonical native compact-source full second-jet range at ANY observation point q. Actual source PDE, constructed genuine q-supported continuous transpose and root genuine translated-test elliptic-order criterion derive exact range equality. No translation/source smoothness/inverse/range/column L1 or GreenGerm premise. AI application Codex AI; root PointLaplaceOrderAt, supported-test translations and pinned OpenAICalderon BSD-3-Clause elliptic order are attributed. -/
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


theorem exists_native_metric_cap_full_secondJet_range_at_point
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

    (hConn : IsConnected (S : Set Y)) (q : Y) (hq : q ∈ (S : Set Y))
    (Kcap Kobs : Compacts Y)
    (hKcapS : (Kcap : Set Y) ⊆ (S : Set Y))
    (hKobsS : (Kobs : Set Y) ⊆ (S : Set Y))
    (hKobsq : (Kobs : Set Y) ∈ 𝓝 q)
    (hqKcap : q ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y)) :
    ∃ J : 𝓓_{Kcap}(Y,ℝ) →L[ℝ] CalderonPatch.ScalarSecondJet (m+1),
      (∀ f, J f = CalderonPatch.smoothSecondJet S.isOpen hq
        (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
          (TestFunction.ofSupportedIn hKcapS f))
        (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) ∧
      J.toLinearMap.range = (CalderonPatch.laplaceOnSecondJet g q).ker := by
  obtain ⟨J,hJ,hH⟩ := exists_native_metric_cap_harmonic_secondJet_CLM
    S g hg T hT Kcap hKcapS q hq hqKcap
  refine ⟨J,hJ,?_⟩
  apply range_sourceSecondJet_of_pointSupported_inversesAt
    q S.isOpen hKobsS hKobsq hg J.toLinearMap
  · exact hH
  · intro D hAnn
    obtain ⟨W,hWsupp,hInverse⟩ :=
      exists_native_metric_cap_annihilator_pointSupported_inverse_at_point
        hn S g hg T hT hSym G hG hToff hConn q hq
        Kcap Kobs hKcapS hKobsS hqKcap hV hVne hVKcap D
        (fun f => by rw [← hJ f]; exact hAnn f)
    refine ⟨W,hWsupp,?_⟩
    intro f
    rw [compactSecondJetAt_eq_smoothSecondJet q S.isOpen hq f]
    exact hInverse f

end WeightedCalderon.DistributionRegularity
end
