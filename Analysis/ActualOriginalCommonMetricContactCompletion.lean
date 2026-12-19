module
public import ActualOriginalGreenContinuationCompletion
public import InitialGreenCommonMetricContact
/-! The SAME original nonlinear pair is completed from genuine common-metric
exterior Green contact. The true original regular component, its PDE/metric
data, the interior matching room and compact source cap are constructed from
the displayed original assumptions and actual contact. No interior kernel
agreement, chosen cap or continuation certificate is an input.
The kernels and their compact-potential smoothness remain explicit analytic
inputs for the paired selected-source factories, not asserted consequences
of coefficient agreement alone.
Codex AI. Reuse: attributed actual original component/metric/PDE,
two-variable Green unique continuation, full Green/gauge continuation and
actual C1 component/closure completion. No collar-only coefficient replaces
the original tensor inside the true component. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal Distributions InnerProductSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem actual_original_common_metric_green_contact_completes_closed_domain
    (D : SmoothBoundedDomain (m+1)) (F1 F2 : X → ℝ) (seed : X)
    (hn : 3 ≤ m+1) (hp : 1<p)
    (γ1 γ2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hF1 : ContDiff ℝ 1 F1) (hF2 : ContDiff ℝ 1 F2)
    (hF1Smooth : ContDiffOn ℝ ∞ F1 (D.carrier : Set X))
    (hweak1 : IsWeakSolution D.carrier p γ1 F1 (gradient F1))
    (hweak2 : IsWeakSolution D.carrier p γ2 F2 (gradient F2))
    (hRelative2 : ContDiffOn ℝ ∞ F2
      (closure (D.carrier : Set X)∩{x | gradient F2 x≠0}))
    (hNon1 : ∀ x∈closure (D.carrier : Set X),gradient F1 x≠0)
    (hSeed : seed∈D.carrier) (hNonSeed : gradient F2 seed≠0)
    (N E : Set X) (hN : IsOpen N) (hE : IsOpen E)
    (P : X) (hPN : P∈N) (hPC : P∈closure (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed))
    (hPE : P∈closure E)
    (gN : CalderonN.MetricField (m+1))
    (hgN : CalderonN.SmoothMetric N gN)
    (G1 G2 : X×X → ℝ)
    (hG1N : CalderonN.GreenGerm N gN G1)
    (hG2N : CalderonN.GreenGerm N gN G2)
    (hG1C : CalderonN.GreenGerm (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)
      (linearizedMetric p γ1 (gradient F1)) G1)
    (hG2C : CalderonN.GreenGerm (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)
      (linearizedMetric p γ2 (gradient F2)) G2)
    (hSmooth1 : ∀ (K : Compacts X),(K : Set X)⊆(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) →
      ∀ f : 𝓓_{K}(X,ℝ),ContDiffOn ℝ ∞ (compactKernelPotential K G1 f) (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed))
    (hSmooth2 : ∀ (K : Compacts X),(K : Set X)⊆(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) →
      ∀ f : 𝓓_{K}(X,ℝ),ContDiffOn ℝ ∞ (compactKernelPotential K G2 f) (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed))
    (hWeightN : EqOn γ1 γ2 ((D.carrier : Set X)∩N))
    (hScalarN : EqOn F1 F2 ((D.carrier : Set X)∩N))
    (hExteriorGreen : EqOn G1 G2 (CalderonN.OffDiagonal (E∩N))) :
    EqOn γ1 γ2 (closure (D.carrier : Set X)) ∧
      EqOn F1 F2 (closure (D.carrier : Set X)) ∧
      EqOn (gradient F1) (gradient F2) (closure (D.carrier : Set X)) ∧
      (∀ x∈closure (D.carrier : Set X),gradient F2 x≠0) ∧
      (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)=(D.carrier : Set X) := by
  obtain ⟨hC,_hConn,_hSeedC,hCS,_hRest⟩ :=
    actual_original_regular_component_metric_and_PDE
      D hn hp γ2 F2 hγ2 hF2 hweak2 hRelative2 seed hSeed hNonSeed
  have hCD : (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)⊆(D.carrier : Set X) :=
    hCS.trans inter_subset_left
  obtain ⟨O,hO,hOConn,hOC,hON,hGreenO,Kcap,V,hCapO,hV,hVne,hVK⟩ :=
    exists_initial_green_matching_region_of_common_metric_contact
      (by omega) N (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) E hN hC hE P hPN hPC hPE
      gN hgN G1 G2 hG1N hG2N hExteriorGreen
  exact actual_original_green_continuation_completes_closed_domain
    D F1 F2 seed hn hp γ1 γ2 hγ1 hγ2 hF1 hF2 hF1Smooth
    hweak1 hweak2 hRelative2 hNon1 hSeed hNonSeed G1 G2 hG1C hG2C
    O hO hOConn hOC Kcap hCapO V hV hVne hVK hSmooth1 hSmooth2
    (fun x hx => hWeightN ⟨hCD (hOC hx),hON hx⟩)
    (fun x hx => hScalarN ⟨hCD (hOC hx),hON hx⟩) hGreenO

end WeightedCalderon.GreenSource
