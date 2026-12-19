module
public import ActualOriginalRegularComponentMetric
public import ActualRegularComponentScalarCompletion
public import GlobalSmoothBackgroundContinuation
/-! Final continuation and closure completion for the SAME original nonlinear
backgrounds. The original weak equations and original F2 relative smoothness
derive all PDE/metric/regularity data on its TRUE noncritical component. The
actual Green germs, compact-source smooth readings and initial original
weight/scalar/kernel agreement are explicit analytic inputs here and are to be
constructed by the actual paired-source factories. They are not declarations
of an inverse theorem. Genuine maximal-region continuation gives agreement on
the component; C1 scalar gradient agreement then fills the entire original
connected domain, and continuity gives EVERY closed-domain value.
Codex AI; attributed original weak-to-classical/metric, true Green/gauge
continuation, actual C1 component completion and Mathlib dense-continuity
proofs are reused. No collar-only tensor is used in the true interior. -/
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
theorem actual_original_green_continuation_completes_closed_domain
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
    (G1 G2 : X×X → ℝ)
    (hG1 : CalderonN.GreenGerm (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) (linearizedMetric p γ1 (gradient F1)) G1)
    (hG2 : CalderonN.GreenGerm (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) (linearizedMetric p γ2 (gradient F2)) G2)
    (O : Set X) (hO : IsOpen O) (hOConn : IsConnected O) (hOC : O⊆(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed))
    (Kcap : Compacts X) (hCapO : (Kcap : Set X)⊆O)
    (V : Set X) (hV : IsOpen V) (hVne : V.Nonempty) (hVK : V⊆(Kcap : Set X))
    (hSmooth1 : ∀ (K : Compacts X),(K : Set X)⊆(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) →
      ∀ f : 𝓓_{K}(X,ℝ),ContDiffOn ℝ ∞ (compactKernelPotential K G1 f) (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed))
    (hSmooth2 : ∀ (K : Compacts X),(K : Set X)⊆(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) →
      ∀ f : 𝓓_{K}(X,ℝ),ContDiffOn ℝ ∞ (compactKernelPotential K G2 f) (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed))
    (hWeightKnown : EqOn γ1 γ2 O) (hScalarKnown : EqOn F1 F2 O)
    (hGreenKnown : EqOn G1 G2 (CalderonN.OffDiagonal O)) :
    EqOn γ1 γ2 (closure (D.carrier : Set X)) ∧
      EqOn F1 F2 (closure (D.carrier : Set X)) ∧
      EqOn (gradient F1) (gradient F2) (closure (D.carrier : Set X)) ∧
      (∀ x∈closure (D.carrier : Set X),gradient F2 x≠0) ∧
      (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)=(D.carrier : Set X) := by
  obtain ⟨hC,hConn,_hSeedC,hCS,hF2C,_ha2C,hγ2C,hPos2,hNon2,
      _hMetric2,_hCoefficient2,_hClassical2,hEquation2⟩ :=
    actual_original_regular_component_metric_and_PDE
      D hn hp γ2 F2 hγ2 hF2 hweak2 hRelative2 seed hSeed hNonSeed
  have hCD : (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)⊆(D.carrier : Set X) := hCS.trans inter_subset_left
  obtain ⟨U1,hD1,hγU1⟩ := hγ1.1
  obtain ⟨U2,hD2,hγU2⟩ := hγ2.1
  have hγ1C : ContDiffOn ℝ ∞ γ1 (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) :=
    hγU1.mono (fun x hx => hD1 (subset_closure (hCD hx)))
  have hPos1 : ∀ x∈(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed),0<γ1 x :=
    fun x hx => hγ1.2 x (subset_closure (hCD hx))
  have hFirstNon : ∀ x∈(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed),gradient F1 x≠0 :=
    fun x hx => hNon1 x (subset_closure (hCD hx))
  have hEquation1 (φ : SmoothTest ⟨(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed),hC⟩) :
      (∫ x : X,⟪flux p (γ1 x) (gradient F1 x),gradient (φ : X → ℝ) x⟫_ℝ)=0 :=
    actual_original_compact_test_equation_on_open_subset D p γ1 F1 hweak1 ⟨(connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed),hC⟩ hCD φ
  have hGlobal := global_agreement_of_smooth_noncritical_backgrounds_with_green_initialization
    p γ1 γ2 F1 F2 hn hC hConn hO hOConn hOC hp
      hγ1C hγ2C (hF1Smooth.mono hCD) hF2C hPos1 hPos2 hFirstNon hNon2
      hEquation1 hEquation2 hG1 hG2 Kcap hCapO hV hVne hVK
      hSmooth1 hSmooth2 hWeightKnown hScalarKnown hGreenKnown
  obtain ⟨hFill,hScalarD,hGradientD,_hNon2D⟩ :=
    actual_regular_component_fills_of_C1_scalar_agreement
      (D.carrier : Set X) D.carrier.isOpen D.connected F1 F2 hF1 hF2
        (fun x hx => hNon1 x (subset_closure hx)) seed hSeed hNonSeed hGlobal.2.1
  have hWeightD : EqOn γ1 γ2 (D.carrier : Set X) := hFill ▸ hGlobal.1
  have hWeightClosed : EqOn γ1 γ2 (closure (D.carrier : Set X)) :=
    hWeightD.of_subset_closure
      (hγU1.continuousOn.mono hD1) (hγU2.continuousOn.mono hD2)
      subset_closure (Subset.refl _)
  have hScalarClosed : EqOn F1 F2 (closure (D.carrier : Set X)) :=
    hScalarD.closure hF1.continuous hF2.continuous
  have hGradientClosed : EqOn (gradient F1) (gradient F2)
      (closure (D.carrier : Set X)) :=
    hGradientD.closure (actual_gradient_continuous_of_C1 F1 hF1)
      (actual_gradient_continuous_of_C1 F2 hF2)
  refine ⟨hWeightClosed,hScalarClosed,hGradientClosed,?_,hFill⟩
  intro x hx
  rw [←hGradientClosed hx]
  exact hNon1 x hx

end WeightedCalderon.GreenSource
