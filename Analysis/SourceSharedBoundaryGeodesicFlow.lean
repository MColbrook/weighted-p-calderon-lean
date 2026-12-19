module
public import SourcePhysicalNormalCoordinates
public import PhysicalParametricNormalEndpoint
public import Proof.CalderonN.MetricPair
import Mathlib.Tactic

/-! ONE actual physical geodesic flow for the entire genuine compact frontier,
chosen before every local chart. A metric-unit-vector bound from compact SPD
comparison gives one positive height valid for EVERY boundary unit normal.
No flow, unit-normal norm cap or collar certificate is supplied. This selector
is a construction layer for shared same-height normal coordinates; local
inverse charts and compatible global collar gluing remain downstream.
New Codex AI, reusing the attributed actual pinned
geodesic-flow and compact metric comparison constructions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_source_shared_boundary_geodesic_flow {n : ℕ}
    (D : SmoothBoundedDomain n) (g : MetricField n) (hg : SmoothMetric univ g) :
    ∃ (r : ℝ) (F : GeodesicPhase n → ℝ → GeodesicPhase n),0<r ∧
      GeodesicFlowOn (fun _ => g)
        (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (Space n))) r F := by
  have hΓ : IsCompact (frontier (D.carrier : Set (Space n))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hK : IsCompact (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (Space n))) :=
    isCompact_singleton.prod hΓ
  have hγ (i j : I n) : ContDiff ℝ ∞ (fun q : ℝ × X n => g q.2 i j) :=
    (contDiffOn_univ.mp (hg.1 i j)).comp contDiff_snd
  exact exists_geodesicFlowOn (contDiff_geodesicSpray hγ (fun _ x => hg.2 x (mem_univ x))) hK

theorem exists_source_shared_boundary_geodesic_height {n : ℕ}
    (D : SmoothBoundedDomain n) (g : MetricField n) (hg : SmoothMetric univ g) :
    ∃ (r : ℝ) (F : GeodesicPhase n → ℝ → GeodesicPhase n) (δ : ℝ),0<r ∧ 0<δ ∧
      GeodesicFlowOn (fun _ => g)
        (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (Space n))) r F ∧
      ∀ x∈frontier (D.carrier : Set (Space n)),∀ v : Space n,
        metricPair g x v v=1 → ∀ t : ℝ,|t| <δ → ‖t • v‖<r := by
  obtain ⟨r,F,hr,hF⟩ := exists_source_shared_boundary_geodesic_flow D g hg
  have hΓ : IsCompact (frontier (D.carrier : Set (Space n))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨c,C,hc,_hC,hCompare⟩ := exists_uniform_metric_comparison hΓ
    (fun i j => (hg.1 i j).continuousOn.mono (subset_univ _))
    (fun x _ => hg.2 x (mem_univ x))
  let M : ℝ := 1+1/c
  have hM : 0<M := by dsimp only [M];positivity
  have hMc : c*M=c+1 := by dsimp only [M];field_simp [hc.ne']
  have hBound (x : Space n) (hx : x∈frontier (D.carrier : Set (Space n)))
      (v : Space n) (hv : metricPair g x v v=1) : ‖v‖≤M := by
    have hlo := (hCompare x hx v).1
    change c*‖v‖^2 ≤ metricPair g x v v at hlo
    rw [hv] at hlo
    by_contra! hn
    have hN : 1<‖v‖ := by
      have hi : 0<1/c := by positivity
      dsimp only [M] at hn
      linarith
    have hcN : c+1<c*‖v‖ := by
      have he := mul_lt_mul_of_pos_left hn hc
      rwa [hMc] at he
    have hPos : 0<c*‖v‖ := by linarith
    have he := mul_lt_mul_of_pos_left hN hPos
    simp only [mul_one] at he
    nlinarith only [hlo,hcN,he,hc]
  let δ : ℝ := r/(M+1)
  have hδ : 0<δ := by dsimp only [δ];positivity
  refine ⟨r,F,δ,hr,hδ,hF,?_⟩
  intro x hx v hv t ht
  have hV := hBound x hx v hv
  calc
    ‖t • v‖=|t| *‖v‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ |t| *(M+1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    _ < δ*(M+1) := mul_lt_mul_of_pos_right ht (by positivity)
    _ = r := by dsimp only [δ];field_simp [show M+1≠0 by positivity]

end WeightedCalderon.GreenSource
