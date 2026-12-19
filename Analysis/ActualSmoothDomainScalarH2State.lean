module
public import PDE.Elliptic.Regularity.Global.H2
public import MatrixKernelPointSource
public import SmoothPhysicalAtlas
public import ActualNativeFiniteGraphLocality
import Mathlib.Tactic
/-! The ORIGINAL smooth-domain scalar H10 equation constructs a genuine
GLOBAL H2 graph with the SAME entire H1 state. Native smooth tensor graphs,
compact SPD ellipticity, a constructed genuine C2 atlas, and pinned principal
H2 regularity discharge every analytic input; no H2/derivative certificate.
Codex AI; PDEAtlas principal H2/graph uniqueness and attributed source geometry. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_scalar_H2_state
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (B : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hB : ∀ i j,(B i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => g x i j)
    (U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    (f0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=⟪f0,baseCoordCLM V⟫_ℝ) :
    ∃ (A : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 ∞ (D.carrier : Set (Space (m+1))))
      (W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1)))),
      (∀ i j,wkpBaseCoordinateCLM (A i j)=B i j) ∧
      lowerOrderCLM (by omega : 1≤2) W=
        (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) ∧
      ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
        interiorVariableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
          (lowerOrderCLM (by omega : 1≤2) W) V=⟪f0,baseCoordCLM V⟫_ℝ := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  let A := globalSmoothTensorGraph D g hg 1
  have hARep (i j : Fin (m+1)) :
      (wkpBaseCoordinateCLM (A i j) : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => g x i j :=
    globalSmoothTensorGraph_base_ae D g hg 1 i j
  have hAB (i j : Fin (m+1)) : wkpBaseCoordinateCLM (A i j)=B i j :=
    Lp.ext ((hARep i j).trans (hB i j).symm)
  have hMatrix : (fun i j => wkpBaseCoordinateCLM (A i j))=B :=
    funext (fun i => funext (hAB i))
  have hWeakA (V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) :
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j))) U V=
          ⟪f0,baseCoordCLM V⟫_ℝ := by
    rw [hMatrix]
    exact hWeak V
  have hPDE : IsWeakDivergenceSolution
      (fun i j => wkpBaseCoordinateCLM (A i j)) f0 U :=
    (isWeakSolution_iff_isWeakDivergenceSolution D.carrier.isOpen _ _ U).mp (by
      intro V
      simpa only [loadFunctional_apply] using hWeakA V)
  obtain ⟨Ac,hAc,hAci⟩ := GreenSource.exists_smooth_physical_boundary_atlas D
  let A2 : SobolevSpace.C2BoundaryAtlas (m+1) (D.carrier : Set (Space (m+1))) :=
    { toC1ExtensionAtlas := Ac
      chart_contDiff_two := fun i => (hAc i).of_le (by simp)
      chart_symm_contDiff_two := fun i => (hAci i).of_le (by simp) }
  obtain ⟨α,hα,hLower⟩ :=
    exists_uniform_lower_of_global_smoothSPD_on_compact
      (closure (D.carrier : Set (Space (m+1)))) D.bounded.isCompact_closure g hg
  obtain ⟨W,hW⟩ := exists_global_h2_of_isWeakDivergenceSolution A2 A
    (fun x i j => g x i j) hARep
    (fun i j => (contDiffOn_univ.mp (hg.1 i j)).of_le (by simp))
    f0 U hPDE α hα (fun x hx => hLower x (subset_closure hx))
  have hLow : lowerOrderCLM (by omega : 1≤2) W=
      (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) := by
    apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
    exact hW
  refine ⟨A,W,hAB,hLow,?_⟩
  intro V
  rw [hLow]
  exact hWeakA V
end WeightedCalderon.CriticalRegularity
