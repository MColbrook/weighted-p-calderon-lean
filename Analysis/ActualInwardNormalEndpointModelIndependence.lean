module
public import ActualInwardGeodesicPhaseUniqueness
public import ChosenSourceNormalWidth
import Mathlib.Tactic
/-! A genuine uniform positive normal strip is independent of the smooth
ambient representative of the ORIGINAL closed-interior metric. Initial
metric-unit normals agree literally; the actual same-velocity trajectories
are identified by the checked Lipschitz ODE argument, then the true radial
identity gives the original same-time physical endpoints. No normal-map
germ/flow uniqueness premise. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.Trace.C1 CalderonPatch
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_source_metric_normals_eq_of_metric_at_frontier
    {n : ℕ} [Fact (0 < n)] [NeZero n] {Ω : Set (X n)}
    [A : Boundary.C1ExtensionAtlas n Ω]
    (g G : MetricField n) (x : frontier Ω) (hEq : g x=G x) :
    sourceBoundaryMetricNormal (A := A) g x=
      sourceBoundaryMetricNormal (A := A) G x := by
  let i : Fin A.N :=
    Classical.choose (exists_chart_source_of_mem_frontier x.property)
  have hxi : (x : X n)∈(A.chart i).source :=
    Classical.choose_spec (exists_chart_source_of_mem_frontier x.property)
  have hPullback :
      pullbackMetric g (fun z => (A.chart i).symm z) (A.chart i x)=
        pullbackMetric G (fun z => (A.chart i).symm z) (A.chart i x) := by
    simp only [pullbackMetric,(A.chart i).left_inv hxi,hEq]
  change physicalChartMetricNormal g i x=physicalChartMetricNormal G i x
  simp only [physicalChartMetricNormal,positiveCoordinateNormal,
    inverseMetricColumn,hPullback]

theorem exists_actual_inward_normal_endpoint_model_independence
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
    (D : SmoothBoundedDomain (m+1))
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1)))]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (g G : MetricField (m+1)) (hg : SmoothMetric univ g) (hG : SmoothMetric univ G)
    (V : Set (X (m+1))) (hV : IsOpen V)
    (hΓV : frontier (D.carrier : Set (X (m+1)))⊆V)
    (hEq : EqOn g G (closure (D.carrier : Set (X (m+1)))∩V))
    (Fg FG : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1))
    {rg rG : ℝ} (hrg : 0<rg) (hrG : 0<rG)
    (hFg : GeodesicFlowOn (fun _ => g)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) rg Fg)
    (hFG : GeodesicFlowOn (fun _ => G)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) rG FG) :
    ∃ δ : ℝ,0<δ ∧
      ∀ (x : frontier (D.carrier : Set (X (m+1)))) t,t∈Icc (0 : ℝ) δ →
        sourceBoundarySharedNormalEndpoint (A := A) Fg g (x,t)=
          sourceBoundarySharedNormalEndpoint (A := A) FG G (x,t) := by
  obtain ⟨dg,hdg,_hEg,_hIg,hAllg⟩ :=
    exists_chosen_source_uniform_shared_normal_width D he hs g hg rg Fg hrg hFg V hV hΓV
  obtain ⟨dG,hdG,_hEG,_hIG,hAllG⟩ :=
    exists_chosen_source_uniform_shared_normal_width D he hs G hG rG FG hrG hFG V hV hΓV
  let δ := min dg dG/2
  have hδ : 0<δ := half_pos (lt_min hdg hdG)
  have hδg : δ≤dg := (half_le_self (lt_min hdg hdG).le).trans (min_le_left _ _)
  have hδG : δ≤dG := (half_le_self (lt_min hdg hdG).le).trans (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro x t ht
  have hN : sourceBoundaryMetricNormal (A := A) g x=
      sourceBoundaryMetricNormal (A := A) G x :=
    actual_source_metric_normals_eq_of_metric_at_frontier g G x
      (hEq ⟨frontier_subset_closure x.property,hΓV x.property⟩)
  have hTimes (s : ℝ) (hs' : s∈Icc (0 : ℝ) δ) :
      (x,s)∈(univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIcc (-dg) dg ∧
      (x,s)∈(univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIcc (-dG) dG := by
    exact ⟨⟨mem_univ _,by constructor <;> linarith [hs'.1,hs'.2]⟩,
      ⟨mem_univ _,by constructor <;> linarith [hs'.1,hs'.2]⟩⟩
  have hRoomg (s : ℝ) (hs' : s∈Icc (0 : ℝ) δ) :
      sourceBoundarySharedNormalEndpoint (A := A) Fg g (x,s)∈
        closure (D.carrier : Set (X (m+1)))∩V := by
    have ha := hAllg (x,s) (hTimes s hs').1
    refine ⟨?_,ha.1⟩
    by_cases hz : s=0
    · subst s
      rw [sourceBoundarySharedNormalEndpoint_rest g hFg]
      exact frontier_subset_closure x.property
    · exact subset_closure (ha.2.1.mpr (by change 0<s;exact lt_of_le_of_ne hs'.1 (Ne.symm hz)))
  have hRoomG (s : ℝ) (hs' : s∈Icc (0 : ℝ) δ) :
      sourceBoundarySharedNormalEndpoint (A := A) FG G (x,s)∈
        closure (D.carrier : Set (X (m+1)))∩V := by
    have ha := hAllG (x,s) (hTimes s hs').2
    refine ⟨?_,ha.1⟩
    by_cases hz : s=0
    · subst s
      rw [sourceBoundarySharedNormalEndpoint_rest G hFG]
      exact frontier_subset_closure x.property
    · exact subset_closure (ha.2.1.mpr (by change 0<s;exact lt_of_le_of_ne hs'.1 (Ne.symm hz)))
  let v : X (m+1) := δ • sourceBoundaryMetricNormal (A := A) g x
  have hvg : v∈closedBall 0 rg := by
    rw [mem_closedBall,dist_zero_right]
    exact (hAllg (x,δ) (hTimes δ ⟨hδ.le,le_rfl⟩).1).2.2.le
  have hvG : v∈closedBall 0 rG := by
    rw [mem_closedBall,dist_zero_right]
    simpa only [v,hN] using
      (hAllG (x,δ) (hTimes δ ⟨hδ.le,le_rfl⟩).2).2.2.le
  have hPositiong (s : ℝ) (hs' : s∈Icc (0 : ℝ) 1) :
      (Fg (0,(x : X (m+1)),v) s).2.1=
        sourceBoundarySharedNormalEndpoint (A := A) Fg g (x,δ*s) := by
    have ht2 : s∈Icc (-2 : ℝ) 2 := by constructor <;> linarith [hs'.1,hs'.2]
    have hh := congrArg (fun q : GeodesicPhase (m+1) => q.2.1)
      (hFg.radial (0,(x : X (m+1))) ⟨rfl,x.property⟩ v hvg s ht2)
    simpa only [sourceBoundarySharedNormalEndpoint,geodesicEndpoint,
      geodesicPhaseScale_apply,v,smul_smul,mul_comm s δ] using hh.symm
  have hPositionG (s : ℝ) (hs' : s∈Icc (0 : ℝ) 1) :
      (FG (0,(x : X (m+1)),v) s).2.1=
        sourceBoundarySharedNormalEndpoint (A := A) FG G (x,δ*s) := by
    have ht2 : s∈Icc (-2 : ℝ) 2 := by constructor <;> linarith [hs'.1,hs'.2]
    have hh := congrArg (fun q : GeodesicPhase (m+1) => q.2.1)
      (hFG.radial (0,(x : X (m+1))) ⟨rfl,x.property⟩ v hvG s ht2)
    simpa only [sourceBoundarySharedNormalEndpoint,geodesicEndpoint,
      geodesicPhaseScale_apply,v,hN,smul_smul,mul_comm s δ] using hh.symm
  have hPhase := actual_geodesic_phase_eq_on_unit_inward_interval
    (D.carrier : Set (X (m+1))) V D.carrier.isOpen hV
    g G hg hG hEq Fg FG hFg hFG x x.property v hvg hvG (by
      intro s hs'
      have hst : δ*s∈Icc (0 : ℝ) δ := by
        constructor <;> nlinarith [hs'.1,hs'.2]
      rw [hPositiong s hs',hPositionG s hs']
      exact ⟨hRoomg (δ*s) hst,hRoomG (δ*s) hst⟩)
  have htd : t/δ∈Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩
  have hPoint := congrArg (fun q : GeodesicPhase (m+1) => q.2.1) (hPhase htd)
  rw [hPositiong (t/δ) htd,hPositionG (t/δ) htd] at hPoint
  have hCancel : δ*(t/δ)=t := by field_simp
  simpa only [hCancel] using hPoint

end WeightedCalderon.GreenSource
