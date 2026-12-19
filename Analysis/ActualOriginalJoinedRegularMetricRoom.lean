module
public import ActualOriginalComponentJoinedMetric
import Mathlib.Tactic

/-! A true open joined regular room containing the ENTIRE original frontier
and the original regular component. It only shrinks the selected collar by
the nonzero set of the SAME global C1 gradient; no interior component is
removed. The original metric remains unchanged throughout C and the selected
metric remains unchanged on the collar. No connected frontier is required.
Codex AI, reusing the attributed original-component
and joined-metric constructions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem exists_actual_original_joined_regular_metric_room
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 1<p)
    (γ F : X→ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (hF : ContDiff ℝ 1 F)
    (hu : IsWeakSolution D.carrier p γ F (gradient F))
    (hRelative : ContDiffOn ℝ ∞ F
      (closure (D.carrier : Set X)∩{x | gradient F x≠0}))
    (seed : X) (hSeed : seed∈D.carrier) (hNonSeed : gradient F seed≠0)
    (N : Set X) (hN : IsOpen N)
    (hFrontier : frontier (D.carrier : Set X)⊆N)
    (hFrontierNon : ∀ x∈frontier (D.carrier : Set X),gradient F x≠0)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (hMatch : ∀ x∈(D.carrier : Set X)∩N,∀ i j,
      CalderonN.divergenceCoeff g x i j=
        LinearizedLocal.coefficient p γ (gradient F) i j x) :
    let C := connectedComponentIn ((D.carrier : Set X)∩{x | gradient F x≠0}) seed
    ∃ (T : Set X) (G : CalderonN.MetricField (m+1)),
      T=(N∩{x | gradient F x≠0})∪C ∧
      IsOpen T ∧ frontier (D.carrier : Set X)⊆T ∧ C⊆T ∧ T⊆N∪C ∧
      (∀ x∈T,gradient F x≠0) ∧ CalderonN.SmoothMetric T G ∧
      EqOn G g N ∧ EqOn G (linearizedMetric p γ (gradient F)) C ∧
      ∀ x∈(D.carrier : Set X)∩T,∀ i j,
        CalderonN.divergenceCoeff G x i j=
          LinearizedLocal.coefficient p γ (gradient F) i j x := by
  dsimp only
  let S := (D.carrier : Set X)∩{x | gradient F x≠0}
  let C := connectedComponentIn S seed
  obtain ⟨hC,_hConn,_hSeedC,hSub,_hFC,_hGradC,_hγC,_hPos,hNon,
      _hMetric,_hTensor,_hPDE,_hTests⟩ :=
    actual_original_regular_component_metric_and_PDE
      D hn hp γ F hγ hF hu hRelative seed hSeed hNonSeed
  obtain ⟨G,hG,hGN,hGC,hTensor⟩ :=
    exists_actual_original_component_joined_smooth_metric
      D hn hp γ F hγ hF hu hRelative seed hSeed hNonSeed N hN g hg hMatch
  have hR : IsOpen {x : X | gradient F x≠0} :=
    isOpen_ne.preimage (actual_gradient_continuous_of_C1 F hF)
  let T := (N∩{x | gradient F x≠0})∪C
  have hTC : T⊆N∪C := by
    intro x hx
    rcases hx with hx|hx
    · exact Or.inl hx.1
    · exact Or.inr hx
  refine ⟨T,G,rfl,(hN.inter hR).union hC,?_,subset_union_right,hTC,?_,?_,
    hGN,hGC,?_⟩
  · intro x hx
    exact Or.inl ⟨hFrontier hx,hFrontierNon x hx⟩
  · intro x hx
    rcases hx with hx|hx
    · exact hx.2
    · exact hNon x hx
  · exact ⟨fun i j => (hG.1 i j).mono hTC,
      fun x hx => hG.2 x (hTC hx)⟩
  · intro x hx i j
    exact hTensor x ⟨hx.1,hTC hx.2⟩ i j

end WeightedCalderon.CriticalRegularity
