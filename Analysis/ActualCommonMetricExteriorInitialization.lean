module
public import ActualSourceExteriorMatrixForm
public import MetricConductivitySmooth
/-! A genuinely common globally smooth metric constructs the actual shared
exterior geometry and symmetric coercive physical form. All geometry, atlas,
coefficient realization and constants are outputs. Boundary contact follows
from the actual exterior frontier; the enlarged domain stays in D union U.
Codex AI; the attributed source normal-collar, trace/Poincare and
compact positive-matrix exterior construction of Codex AI
is reused without changing its source. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Metric Topology CalderonN SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open SobolevSpace.GraphSpace
open scoped ContDiff ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m + 1)] [NeZero (m + 1)]

theorem exists_actual_common_metric_exterior_initialization
    (D : SmoothBoundedDomain (m + 1))
    (g : MetricField (m + 1)) (hg : SmoothMetric univ g)
    (U : Set (X (m + 1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m + 1))) ⊆ U) :
    ∃ (Dhat : SmoothBoundedDomain (m + 1))
      (O : TopologicalSpace.Opens (X (m + 1)))
      (BO : Boundary.C1ExtensionAtlas (m + 1) (O : Set (X (m + 1)))),
      (∀ i : Fin BO.N, ContDiff ℝ ∞ (fun z => BO.chart i z)) ∧
      (∀ i : Fin BO.N, ContDiff ℝ ∞ (fun z => (BO.chart i).symm z)) ∧
      closure (D.carrier : Set (X (m + 1))) ⊆ Dhat.carrier ∧
      (Dhat.carrier : Set (X (m + 1))) ⊆ (D.carrier : Set (X (m + 1))) ∪ U ∧
      (O : Set (X (m + 1))) =
        (Dhat.carrier : Set (X (m + 1))) \ closure (D.carrier : Set (X (m + 1))) ∧
      frontier (O : Set (X (m + 1))) =
        frontier (D.carrier : Set (X (m + 1))) ∪
          frontier (Dhat.carrier : Set (X (m + 1))) ∧
      (O : Set (X (m + 1))) ⊆ U ∧
      frontier (D.carrier : Set (X (m + 1))) ⊆ closure (O : Set (X (m + 1))) ∧
      Bornology.IsBounded (O : Set (X (m + 1))) ∧ HasSmoothBoundary O ∧
      letI : Boundary.C1ExtensionAtlas (m + 1) (O : Set (X (m + 1))) := BO
      ∃ (bE : Fin (m + 1) → Fin (m + 1) →
          DerivLp (m + 1) ∞ (O : Set (X (m + 1)))) (α : ℝ),
        (∀ i j, (bE i j : X (m + 1) → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m + 1) (O : Set (X (m + 1)))]
            fun x => divergenceCoeff g x i j) ∧
        AEUniformlyElliptic bE α ∧ AESymmetricCoefficient bE ∧
        IsCoercive (exteriorMatrixForm O
          (frontier (Dhat.carrier : Set (X (m + 1)))) bE) ∧
        (∀ u v : partialDirichletH1 O
            (frontier (Dhat.carrier : Set (X (m + 1)))),
          exteriorMatrixForm O (frontier (Dhat.carrier : Set (X (m + 1)))) bE u v =
            exteriorMatrixForm O
              (frontier (Dhat.carrier : Set (X (m + 1)))) bE v u) ∧
        ∀ u v : partialDirichletH1 O
            (frontier (Dhat.carrier : Set (X (m + 1)))),
          Integrable (fun x => ∑ i, ∑ j, divergenceCoeff g x i j *
            (wkpGradientCLM (u : HkSpaceOn (m + 1) 1
              (O : Set (X (m + 1))))) x j *
            (wkpGradientCLM (v : HkSpaceOn (m + 1) 1
              (O : Set (X (m + 1))))) x i)
            (SobolevSpace.domainMeasure (m + 1) (O : Set (X (m + 1)))) ∧
          exteriorMatrixForm O (frontier (Dhat.carrier : Set (X (m + 1)))) bE u v =
            ∫ x, ∑ i, ∑ j, divergenceCoeff g x i j *
              (wkpGradientCLM (u : HkSpaceOn (m + 1) 1
                (O : Set (X (m + 1))))) x j *
              (wkpGradientCLM (v : HkSpaceOn (m + 1) 1
                (O : Set (X (m + 1))))) x i
              ∂SobolevSpace.domainMeasure (m + 1) (O : Set (X (m + 1))) := by
  classical
  obtain ⟨B, he, hs, r, F, δ, Dhat, A, O, hr, hδ, hF, hOpen, hEU,
    hSide, hHat, hA, hO, hClosure, hExterior, hOA, hAU, hBoundA,
    hBoundO, hSmoothA, hSmoothO, hDisjointA, BA, hea, hsa, BO, heo,
    hso, H, hH, hFrontHat, hFrontO, χ, hχ, hχc, hχRoom, hχone,
    hχzero, hΓO, hValue, hLift, C, hC, hPoincare, bE, α, hRep,
    hEll, hSym, hCoercive, hIntegral⟩ :=
      exists_actual_source_exterior_physical_matrix_form D g hg
        (divergenceCoeff g) (smoothMetric_divergenceCoeff_global g hg) U hU hΓU
  letI : Boundary.C1ExtensionAtlas (m + 1) (O : Set (X (m + 1))) := BO
  have hHatSub : (Dhat.carrier : Set (X (m + 1))) ⊆
      (D.carrier : Set (X (m + 1))) ∪ U := by
    intro x hx
    rw [hHat] at hx
    rcases hx with hx | ⟨q, hq, rfl⟩
    · exact Or.inl hx
    · right
      apply hEU
      refine ⟨q, ⟨hq.1, ?_⟩, rfl⟩
      constructor <;> linarith [hq.2.1, hq.2.2]
  exact ⟨Dhat, O, BO, heo, hso, hClosure, hHatSub, hExterior, hFrontO,
    hOA.trans hAU, (fun _ hx => frontier_subset_closure (hΓO hx)),
    hBoundO, hSmoothO, bE, α, hRep, hEll, hSym, hCoercive,
    exteriorMatrixForm_symmetric O _ bE hSym, hIntegral⟩

end WeightedCalderon.GreenSource
