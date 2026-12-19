module
public import OriginalSmoothRegularRestrictions
public import IntrinsicBoundaryGauge
/-! The SAME compact smooth collar scalar model inherits the ACTUAL original
weak equation on its true collar, and its boundary values/gradient/original
normal flux are read pointwise on the whole stated frontier patch. Original
positive weights also construct a common positive smooth ambient room.
No global weak equation for the collar model is asserted.
Codex AI; attributed original all-W01p compact tests, genuine support
calculus, actual intrinsic flux definition and smooth original weight room
are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
local notation "X" => Space (m+1)

theorem actual_original_collar_model_compact_test_equation
    (D : SmoothBoundedDomain (m+1))
    (γ u Ψ : X → ℝ) (g : X → X)
    (hu : IsWeakSolution D.carrier p γ u g)
    (O : Set X) (hO : IsOpen O)
    (hGradient : EqOn (gradient Ψ) g ((D.carrier : Set X)∩O))
    (φ : SmoothTest ⟨O∩(D.carrier : Set X),hO.inter D.carrier.isOpen⟩) :
    (∫ x : X,⟪flux p (γ x) (gradient Ψ x),gradient (φ : X → ℝ) x⟫_ℝ)=0 := by
  let ψ : SmoothTest D.carrier :=
    ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans inter_subset_right⟩
  have hWeak := hu.compact_test_flux_eq_zero D ψ
  calc
    _=(∫ x : X,⟪flux p (γ x) (g x),gradient (φ : X → ℝ) x⟫_ℝ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        dsimp only
        by_cases hx : x∈O∩(D.carrier : Set X)
        · rw [hGradient ⟨hx.2,hx.1⟩]
        · have hout : x∉tsupport (φ : X → ℝ) :=
            fun hs => hx (φ.tsupport_subset hs)
          have hz : gradient (φ : X → ℝ) x=0 := by
            rw [gradient,fderiv_of_notMem_tsupport ℝ hout,map_zero]
          rw [hz,inner_zero_right,inner_zero_right])
    _=0 := hWeak

theorem actual_original_collar_model_cauchy_readout
    (D : SmoothBoundedDomain (m+1)) (γ F Ψ : X → ℝ) (O : Set X)
    (hValues : EqOn Ψ F (closure (D.carrier : Set X)∩O))
    (hGradient : EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)∩O)) :
    EqOn Ψ F (O∩frontier (D.carrier : Set X)) ∧
      EqOn (gradient Ψ) (gradient F) (O∩frontier (D.carrier : Set X)) ∧
      EqOn (originalNonlinearNormalFlux D p γ Ψ)
        (originalNonlinearNormalFlux D p γ F) (O∩frontier (D.carrier : Set X)) := by
  refine ⟨(fun x hx => hValues ⟨frontier_subset_closure hx.2,hx.1⟩),
    (fun x hx => hGradient ⟨frontier_subset_closure hx.2,hx.1⟩),?_⟩
  intro x hx
  dsimp only [originalNonlinearNormalFlux,SobolevSpace.Trace.C1.normalFlux]
  rw [hGradient ⟨frontier_subset_closure hx.2,hx.1⟩]

theorem exists_original_positive_smooth_common_collar_room
    (D : SmoothBoundedDomain (m+1)) (γ1 γ2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (O : Set X) (hO : IsOpen O)
    (hBoundary : frontier (D.carrier : Set X)⊆O) :
    ∃ U : Set X,IsOpen U ∧ frontier (D.carrier : Set X)⊆U ∧ U⊆O ∧
      ContDiffOn ℝ ∞ γ1 U ∧ ContDiffOn ℝ ∞ γ2 U ∧
      (∀ x∈U,0<γ1 x) ∧ ∀ x∈U,0<γ2 x := by
  obtain ⟨V1,hDV1,hγ1V⟩ := hγ1.1
  obtain ⟨V2,hDV2,hγ2V⟩ := hγ2.1
  let P1 : Set X := (V1 : Set X)∩γ1 ⁻¹' Ioi 0
  let P2 : Set X := (V2 : Set X)∩γ2 ⁻¹' Ioi 0
  have hP1 : IsOpen P1 :=
    hγ1V.continuousOn.isOpen_inter_preimage V1.isOpen isOpen_Ioi
  have hP2 : IsOpen P2 :=
    hγ2V.continuousOn.isOpen_inter_preimage V2.isOpen isOpen_Ioi
  let U := (O∩P1)∩P2
  refine ⟨U,(hO.inter hP1).inter hP2,?_,
    (fun x hx => hx.1.1),
    hγ1V.mono (fun x hx => hx.1.2.1),
    hγ2V.mono (fun x hx => hx.2.1),
    (fun x hx => hx.1.2.2),(fun x hx => hx.2.2)⟩
  intro x hx
  have hClosed := frontier_subset_closure hx
  exact ⟨⟨hBoundary hx,⟨hDV1 hClosed,hγ1.2 x hClosed⟩⟩,
    ⟨hDV2 hClosed,hγ2.2 x hClosed⟩⟩

end WeightedCalderon.CriticalRegularity
