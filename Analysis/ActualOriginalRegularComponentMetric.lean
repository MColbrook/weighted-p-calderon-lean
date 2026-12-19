module
public import OriginalSmoothRegularRestrictions
public import LinearizedConductivityMetric
public import LocalWeakFlux
public import ActualClosedDomainScalarGradientAgreement
/-! On the TRUE connected component of the SAME original C1 scalar's
noncritical set, its accepted relative smoothness supplies actual scalar and
gradient smoothness. The original weak equation supplies both genuine compact
tests and the literal classical divergence PDE. The actual nonlinear metric
matches the original tensor throughout this component; no collar-only global
SPD extension is used away from its matching collar.
Codex AI; attributed original compact weak tests, classical flux
uniqueness, actual gradient calculus, genuine connected components and
linearized conductivity metric algebra are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem actual_original_regular_component_metric_and_PDE
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 1 < p)
    (γ F : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (hF : ContDiff ℝ 1 F)
    (hu : IsWeakSolution D.carrier p γ F (gradient F))
    (hRelative : ContDiffOn ℝ ∞ F
      (closure (D.carrier : Set X)∩{x | gradient F x≠0}))
    (seed : X) (hSeed : seed∈D.carrier) (hNonSeed : gradient F seed≠0) :
    let C := connectedComponentIn ((D.carrier : Set X)∩{x | gradient F x≠0}) seed
    IsOpen C ∧ IsConnected C ∧ seed∈C ∧
      C⊆(D.carrier : Set X)∩{x | gradient F x≠0} ∧
      ContDiffOn ℝ ∞ F C ∧ ContDiffOn ℝ ∞ (gradient F) C ∧
      ContDiffOn ℝ ∞ γ C ∧ (∀ x∈C,0<γ x) ∧
      (∀ x∈C,gradient F x≠0) ∧
      CalderonN.SmoothMetric C (linearizedMetric p γ (gradient F)) ∧
      (∀ x∈C,∀ i j : Fin (m+1),
        CalderonN.divergenceCoeff (linearizedMetric p γ (gradient F)) x i j =
          LinearizedLocal.coefficient p γ (gradient F) i j x) ∧
      (∀ x∈C,PDE.divergence (fun y => flux p (γ y) (gradient F y)) x=0) ∧
      ∀ φ : SmoothTest ⟨C,by
        exact (D.carrier.isOpen.inter
          (isClosed_eq (actual_gradient_continuous_of_C1 F hF)
            continuous_const).isOpen_compl).connectedComponentIn⟩,
        (∫ x : X,⟪flux p (γ x) (gradient F x),gradient (φ : X → ℝ) x⟫_ℝ)=0 := by
  let S := (D.carrier : Set X)∩{x | gradient F x≠0}
  let C := connectedComponentIn S seed
  have hS : IsOpen S :=
    D.carrier.isOpen.inter
      (isClosed_eq (actual_gradient_continuous_of_C1 F hF)
        continuous_const).isOpen_compl
  have hSeedS : seed∈S := ⟨hSeed,hNonSeed⟩
  have hC : IsOpen C := hS.connectedComponentIn
  have hConn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hSeedS
  have hSeedC : seed∈C := mem_connectedComponentIn hSeedS
  have hCS : C⊆S := connectedComponentIn_subset S seed
  have hCD : C⊆(D.carrier : Set X) := hCS.trans inter_subset_left
  have hFC : ContDiffOn ℝ ∞ F C :=
    hRelative.mono (fun x hx => ⟨subset_closure (hCD hx),(hCS hx).2⟩)
  have hGradientC : ContDiffOn ℝ ∞ (gradient F) C :=
    NonlinearRegularity.gradient_contDiffOn_infty C hC F hFC
  obtain ⟨U,hDU,hγU⟩ := hγ.1
  have hγC : ContDiffOn ℝ ∞ γ C :=
    hγU.mono (fun x hx => hDU (subset_closure (hCD hx)))
  have hPos : ∀ x∈C,0<γ x := fun x hx => hγ.2 x (subset_closure (hCD hx))
  have hNon : ∀ x∈C,gradient F x≠0 := fun x hx => (hCS hx).2
  refine ⟨hC,hConn,hSeedC,hCS,hFC,hGradientC,hγC,hPos,hNon,
    smoothMetric_linearized hC p hp γ (gradient F) hγC hGradientC hPos hNon,
    ?_,?_,?_⟩
  · intro x hx i j
    exact divergenceCoeff_linearized (by omega) p hp γ (gradient F) x
      (hPos x hx) (hNon x hx) i j
  · intro x hx
    exact hu.classical_flux_divergence_on_smooth_window D C hC hγC hFC hNon x
      ⟨hCD hx,hx⟩
  · intro φ
    exact actual_original_compact_test_equation_on_open_subset D p γ F hu
      ⟨C,hC⟩ hCD φ

end WeightedCalderon.CriticalRegularity
