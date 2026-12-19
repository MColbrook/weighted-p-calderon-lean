module
public import ActualOriginalRegularComponentMetric
public import MetricConductivityRecovery
import Mathlib.Tactic

/-! A true joined metric for BOTH p ranges. On the original regular component
it is the ORIGINAL nonlinear metric; on an actual matched smooth collar it is
the selected collar metric. Their overlap equality is DERIVED by the proved
injectivity of density-times-inverse in n>=3. Smoothness and positivity follow
on the actual OPEN UNION by genuine germs. No connected frontier, collar-only
replacement, desired metric equality or analytic certificate is assumed.
Codex AI; Root's original-component construction and
Physical's inverse-conductivity recovery retain their existing attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem exists_actual_original_component_joined_smooth_metric
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 1<p)
    (γ F : X→ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (hF : ContDiff ℝ 1 F)
    (hu : IsWeakSolution D.carrier p γ F (gradient F))
    (hRelative : ContDiffOn ℝ ∞ F
      (closure (D.carrier : Set X)∩{x | gradient F x≠0}))
    (seed : X) (hSeed : seed∈D.carrier) (hNonSeed : gradient F seed≠0)
    (N : Set X) (hN : IsOpen N)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (hMatch : ∀ x∈(D.carrier : Set X)∩N,∀ i j,
      CalderonN.divergenceCoeff g x i j=
        LinearizedLocal.coefficient p γ (gradient F) i j x) :
    let C := connectedComponentIn ((D.carrier : Set X)∩{x | gradient F x≠0}) seed
    ∃ G : CalderonN.MetricField (m+1),
      CalderonN.SmoothMetric (N∪C) G ∧ EqOn G g N ∧
      EqOn G (linearizedMetric p γ (gradient F)) C ∧
      ∀ x∈(D.carrier : Set X)∩(N∪C),∀ i j,
        CalderonN.divergenceCoeff G x i j=
          LinearizedLocal.coefficient p γ (gradient F) i j x := by
  classical
  dsimp only
  let C := connectedComponentIn ((D.carrier : Set X)∩{x | gradient F x≠0}) seed
  obtain ⟨hC,_hConn,_hSeedC,hSub,_hFC,_hGradC,_hγC,_hPos,_hNon,
      hMetric,hTensor,_hPDE,_hTests⟩ :=
    actual_original_regular_component_metric_and_PDE
      D hn hp γ F hγ hF hu hRelative seed hSeed hNonSeed
  let G : CalderonN.MetricField (m+1) :=
    fun x => if x∈C then linearizedMetric p γ (gradient F) x else g x
  have hGC : EqOn G (linearizedMetric p γ (gradient F)) C := by
    intro x hx
    exact if_pos hx
  have hGN : EqOn G g N := by
    intro x hx
    by_cases hxc : x∈C
    · change (if x∈C then linearizedMetric p γ (gradient F) x else g x)=g x
      rw [if_pos hxc]
      exact metric_eq_of_divergenceCoeff_eq_at (by omega)
        (linearizedMetric p γ (gradient F)) g x (hMetric.2 x hxc) (hg.2 x (mem_univ x))
        (fun i j => (hTensor x hxc i j).trans (hMatch x ⟨(hSub hxc).1,hx⟩ i j).symm)
    · exact if_neg hxc
  have hSmooth : CalderonN.SmoothMetric (N∪C) G := by
    refine ⟨?_,?_⟩
    · intro i j
      have hSN : ContDiffOn ℝ ∞ (fun x => G x i j) N :=
        ((hg.1 i j).mono (subset_univ N)).congr
          (fun x hx => congrArg (fun M : CalderonN.Mat (m+1) => M i j) (hGN hx))
      have hSC : ContDiffOn ℝ ∞ (fun x => G x i j) C :=
        (hMetric.1 i j).congr
          (fun x hx => congrArg (fun M : CalderonN.Mat (m+1) => M i j) (hGC hx))
      exact hSN.union_of_isOpen hSC hN hC
    · intro x hx
      rcases hx with hx|hx
      · rw [hGN hx]
        exact hg.2 x (mem_univ x)
      · rw [hGC hx]
        exact hMetric.2 x hx
  refine ⟨G,hSmooth,hGN,hGC,?_⟩
  intro x hx i j
  rcases hx.2 with hxN|hxC
  · have h := hMatch x ⟨hx.1,hxN⟩ i j
    simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hGN hxN] using! h
  · have h := hTensor x hxC i j
    simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hGC hxC] using! h

end WeightedCalderon.CriticalRegularity
