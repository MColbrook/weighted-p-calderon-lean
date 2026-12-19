module
public import ActualOriginalCommonMetricContactCompletion
public import BareGreenCompactPotentials
/-! Complete the SAME original nonlinear pair from genuine exterior Green
contact WITHOUT a caller compact-potential smoothness premise.
Original weak/regularity/noncritical data construct BOTH actual original
metrics on the true second regular component. The attributed bare GreenGerm
compact-source theorem derives ALL smooth-source potentials directly.
The previously checked common-contact continuation adapter then constructs
the interior matching room/cap and proves ENTIRE closed-domain agreement.
Kernels/exterior agreement remain explicit analytic inputs supplied by the
actual paired source factories; no source-only global inverse is asserted here.
Codex AI. Reuse: original metric/PDE and actual gradient calculus;
BareGreenCompactPotentials (Codex AI, pinned OpenAICalderon
BSD-3-Clause and Mathlib/metric-extension proofs); actual common-contact,
Green/gauge continuation and original C1 component/closure completion. -/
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

theorem actual_original_bare_green_contact_completes_closed_domain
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
    (hWeightN : EqOn γ1 γ2 ((D.carrier : Set X)∩N))
    (hScalarN : EqOn F1 F2 ((D.carrier : Set X)∩N))
    (hExteriorGreen : EqOn G1 G2 (CalderonN.OffDiagonal (E∩N))) :
    EqOn γ1 γ2 (closure (D.carrier : Set X)) ∧
      EqOn F1 F2 (closure (D.carrier : Set X)) ∧
      EqOn (gradient F1) (gradient F2) (closure (D.carrier : Set X)) ∧
      (∀ x∈closure (D.carrier : Set X),gradient F2 x≠0) ∧
      (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)=(D.carrier : Set X) := by
  let C := connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed
  obtain ⟨hC,_hConn,_hSeedC,hCS,_hF2C,_ha2C,_hγ2C,_hPos2,_hNon2,
      hMetric2,_hCoeff2,_hClassical2,_hEq2⟩ :=
    actual_original_regular_component_metric_and_PDE
      D hn hp γ2 F2 hγ2 hF2 hweak2 hRelative2 seed hSeed hNonSeed
  have hCD : C⊆(D.carrier : Set X) := hCS.trans inter_subset_left
  obtain ⟨U1,hD1,hγU1⟩ := hγ1.1
  have hγ1C : ContDiffOn ℝ ∞ γ1 C :=
    hγU1.mono (fun x hx => hD1 (subset_closure (hCD hx)))
  have hPos1 : ∀ x∈C,0<γ1 x :=
    fun x hx => hγ1.2 x (subset_closure (hCD hx))
  have hNon1C : ∀ x∈C,gradient F1 x≠0 :=
    fun x hx => hNon1 x (subset_closure (hCD hx))
  have hGrad1C : ContDiffOn ℝ ∞ (gradient F1) C :=
    NonlinearRegularity.gradient_contDiffOn_infty C hC F1 (hF1Smooth.mono hCD)
  have hMetric1 : CalderonN.SmoothMetric C (linearizedMetric p γ1 (gradient F1)) :=
    smoothMetric_linearized hC p hp γ1 (gradient F1)
      hγ1C hGrad1C hPos1 hNon1C
  have hSmooth1 (K : Compacts X) (hKC : (K : Set X)⊆C) (f : 𝓓_{K}(X,ℝ)) :
      ContDiffOn ℝ ∞ (compactKernelPotential K G1 f) C :=
    ordinary_compact_kernel_potential_smooth_of_bareGreenGerm
      (by omega) hC hMetric1 hG1C K hKC f
  have hSmooth2 (K : Compacts X) (hKC : (K : Set X)⊆C) (f : 𝓓_{K}(X,ℝ)) :
      ContDiffOn ℝ ∞ (compactKernelPotential K G2 f) C :=
    ordinary_compact_kernel_potential_smooth_of_bareGreenGerm
      (by omega) hC hMetric2 hG2C K hKC f
  exact actual_original_common_metric_green_contact_completes_closed_domain
    D F1 F2 seed hn hp γ1 γ2 hγ1 hγ2 hF1 hF2 hF1Smooth
    hweak1 hweak2 hRelative2 hNon1 hSeed hNonSeed
    N E hN hE P hPN hPC hPE gN hgN G1 G2 hG1N hG2N hG1C hG2C
    hSmooth1 hSmooth2 hWeightN hScalarN hExteriorGreen

end WeightedCalderon.GreenSource
