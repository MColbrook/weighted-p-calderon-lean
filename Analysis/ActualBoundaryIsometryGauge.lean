module
public import SourcePhysicalGaugeBoundary
public import PhysicalSourceMetricReadout
/-! Actual nonlinear boundary gauge rigidity from a genuine constructed
extension-metric isometry and literal ORIGINAL tensor matching.
The target band map is constructed by continuity at the fixed boundary
point; original linearized-metric equality is proved by inverse
conductivity algebra. Actual signed-band nonlinear smoothness, PDE,
Dirichlet and ORIGINAL normal-flux equality remain explicit.
Codex AI; Root's separately reviewed source
Lemma 6.2 and attributed metric/readout/topology proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter Metric CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology Gradient InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem actual_boundary_gauge_from_matched_extension_isometry
    (hn : 2 < m + 1) (p : ℝ) (hp : 1<p)
    (D : SmoothBoundedDomain (m+1)) (U : Set E) (hU : IsOpen U)
    (γ1 γ2 u1 u2 : E→ℝ)
    (hγ1 : ContDiffOn ℝ ∞ γ1 U) (hγ2 : ContDiffOn ℝ ∞ γ2 U)
    (hu1 : ContDiffOn ℝ ∞ u1 U) (hu2 : ContDiffOn ℝ ∞ u2 U)
    (hγ1pos : ∀ x∈U,0<γ1 x) (hγ2pos : ∀ x∈U,0<γ2 x)
    (hne1 : ∀ x∈U,gradient u1 x≠0) (hne2 : ∀ x∈U,gradient u2 x≠0)
    (heq1 : ∀ φ : SmoothTest ⟨U∩(D.carrier : Set E),hU.inter D.carrier.isOpen⟩,
      (∫ x : E,⟪flux p (γ1 x) (gradient u1 x),gradient (φ : E→ℝ) x⟫_ℝ)=0)
    (heq2 : ∀ φ : SmoothTest ⟨U∩(D.carrier : Set E),hU.inter D.carrier.isOpen⟩,
      (∫ x : E,⟪flux p (γ2 x) (gradient u2 x),gradient (φ : E→ℝ) x⟫_ℝ)=0)
    (g1 g2 : MetricField (m+1)) (hg1 : SmoothMetric univ g1) (hg2 : SmoothMetric univ g2)
    (hC1 : ∀ x∈U∩(D.carrier : Set E),∀ i j,
      divergenceCoeff g1 x i j=LinearizedLocal.coefficient p γ1 (gradient u1) i j x)
    (hC2 : ∀ x∈U∩(D.carrier : Set E),∀ i j,
      divergenceCoeff g2 x i j=LinearizedLocal.coefficient p γ2 (gradient u2) i j x)
    (hDir : EqOn u1 u2 (U∩frontier (D.carrier : Set E)))
    (hFlux : EqOn (originalNonlinearNormalFlux D p γ1 u1)
      (originalNonlinearNormalFlux D p γ2 u2) (U∩frontier (D.carrier : Set E)))
    (F : OpenPartialHomeomorph E E)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hMetric : EqOn g1 (pullbackMetric g2 F) F.source)
    (V : Set E) (hV : IsOpen V) (hVU : V⊆F.source∩U)
    (hFix : EqOn F id (V∩frontier (D.carrier : Set E)))
    (hSide : MapsTo F (V∩(D.carrier : Set E)) (D.carrier : Set E))
    (P : E) (hPV : P∈V) (hP : P∈frontier (D.carrier : Set E)) :
    ∃ W : Set E,IsOpen W ∧ P∈W ∧ W⊆V ∧
      IsConnected (W∩(D.carrier : Set E)) ∧
      EqOn F id (W∩(D.carrier : Set E)) ∧
      EqOn u1 u2 (W∩(D.carrier : Set E)) ∧
      EqOn γ1 γ2 (W∩(D.carrier : Set E)) := by
  have hFV : ContDiffOn ℝ ∞ F V:=hF.mono (fun _ hx => (hVU hx).1)
  have hFP : F P=P:=hFix ⟨hPV,hP⟩
  have hCont := hFV.continuousOn.continuousAt (hV.mem_nhds hPV)
  have hNear : {x : E | x∈V ∧ F x∈U}∈𝓝 P:=
    inter_mem (hV.mem_nhds hPV) (hCont.eventually (by
      change U∈𝓝 (F P)
      rw [hFP]
      exact hU.mem_nhds (hVU hPV).2))
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.mp hNear
  let N : Set E:=ball P r
  have hPN : P∈N:=mem_ball_self hr
  have hNV : N⊆V:=fun _ hx => (hBall hx).1
  have hNU : N⊆U:=fun _ hx => (hVU (hNV hx)).2
  have hNF : N⊆F.source:=fun _ hx => (hVU (hNV hx)).1
  have hMap : MapsTo F N U:=fun _ hx => (hBall hx).2
  have hMapD : MapsTo F (N∩(D.carrier : Set E)) (U∩(D.carrier : Set E)):=
    fun _ hx => ⟨hMap hx.1,hSide ⟨hNV hx.1,hx.2⟩⟩
  have hOriginalMetric:=actual_physical_linearized_metric_pullback_of_coefficient_matching
    hn (N∩(D.carrier : Set E)) (U∩(D.carrier : Set E)) F hMapD
    g1 g2 p γ1 γ2 (gradient u1) (gradient u2)
    (fun x _ => hg1.2 x (mem_univ x)) (fun x _ => hg2.2 x (mem_univ x))
    (fun x hx => hC1 x ⟨hNU hx.1,hx.2⟩) hC2
    (fun x hx => hMetric (hNF hx.1))
  have heqN : ∀ φ : SmoothTest ⟨N∩(D.carrier : Set E),isOpen_ball.inter D.carrier.isOpen⟩,
      (∫ x : E,⟪flux p (γ1 x) (gradient u1 x),gradient (φ : E→ℝ) x⟫_ℝ)=0:=by
    intro φ
    exact heq1 ⟨φ,φ.contDiff,φ.hasCompactSupport,
      φ.tsupport_subset.trans (fun _ hx => ⟨hNU hx.1,hx.2⟩)⟩
  obtain ⟨W,hW,hPW,hWN,hConn,hFid,hUs,hGs⟩:=
    physical_gauge_identity_boundary_of_source_cauchy_data hn p hp D N U
      isOpen_ball hU γ1 γ2 u1 u2 (hγ1.mono hNU) hγ2 (hu1.mono hNU) hu2
      (fun x hx => hγ1pos x (hNU hx)) hγ2pos
      (fun x hx => hne1 x (hNU hx)) hne2 heqN heq2
      F (hF.mono hNF) hMap
      (fun _ hx => hSide ⟨hNV hx.1,hx.2⟩)
      (fun _ hx => hFix ⟨hNV hx.1,hx.2⟩) hOriginalMetric
      (fun _ hx => hDir ⟨hNU hx.1,hx.2⟩)
      (fun _ hx => hFlux ⟨hNU hx.1,hx.2⟩) P hPN hP
  exact ⟨W,hW,hPW,hWN.trans hNV,hConn,hFid,hUs,hGs⟩

end WeightedCalderon.PhysicalExterior
