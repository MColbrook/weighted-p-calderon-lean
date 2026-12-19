module
public import SmoothSourceChartMetricTransition
/-! An ACTUAL local physical isometry is constructed by composing two
genuine smooth charts whose pulled metrics agree on a signed ball.
Both open domains, inverse maps and source/target smoothness are
constructed; this is not a supplied isometry. The known open physical
agreement is retained. Codex AI reuses Root's
attributed actual chart restriction and metric chain-rule proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => X (m+1)

theorem exists_actual_physical_chart_transition_isometry
    {Ω W : Set E} (hΩ : IsOpen Ω) (hW : IsOpen W)
    (e1 e2 : OpenPartialHomeomorph E E)
    (he1Ω : e1.source⊆Ω) (he2Ω : e2.source⊆Ω)
    (he1 : ContDiffOn ℝ ∞ e1 e1.source)
    (hei1 : ContDiffOn ℝ ∞ e1.symm e1.target)
    (he2 : ContDiffOn ℝ ∞ e2 e2.source)
    (hei2 : ContDiffOn ℝ ∞ e2.symm e2.target)
    (hTarget : e1.target=e2.target)
    (P : E) (hP1 : P∈e1.source) (hP2 : P∈e2.source) (hPoint : e1 P=e2 P)
    (g1 g2 : MetricField (m+1))
    (r : ℝ) (hr : 0<r) (hBall : ball (e1 P) r⊆e1.target)
    (hMetric : EqOn (pullbackMetric g1 e1.symm) (pullbackMetric g2 e2.symm)
      (ball (e1 P) r))
    (hEqCharts : EqOn e1 e2 (W∩(e1.source∩e2.source))) :
    ∃ F : OpenPartialHomeomorph E E,
      (F : E→E)=e2.symm ∘ e1 ∧
      (F.symm : E→E)=e1.symm ∘ e2 ∧
      P∈F.source ∧ P∈F.target ∧ F P=P ∧
      F.source⊆Ω ∧ F.target⊆Ω ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      EqOn g1 (pullbackMetric g2 F) F.source ∧
      ∃ U : Set E,IsOpen U ∧ P∈U ∧ U⊆F.source∩e2.source ∧
        EqOn F id (W∩U) := by
  have hBall2 : ball (e1 P) r⊆e2.target:=fun _ hx => hTarget ▸ hBall hx
  obtain ⟨a1,hSource1,hTarget1,hFunc1,hInverse1,ha1,hai1⟩:=
    restrict_smooth_chart_to_open_target e1 he1 hei1 isOpen_ball hBall
  obtain ⟨a2,hSource2,hTarget2,hFunc2,hInverse2,ha2,hai2⟩:=
    restrict_smooth_chart_to_open_target e2 he2 hei2 isOpen_ball hBall2
  let F : OpenPartialHomeomorph E E:=a1.trans a2.symm
  have hFS : F.source=a1.source:=by
    ext x
    change (x∈a1.source ∧ a1 x∈a2.target) ↔ x∈a1.source
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx,(hTarget1.trans hTarget2.symm) ▸ a1.map_source hx⟩
  have hFT : F.target=a2.source:=by
    ext x
    change (x∈a2.source ∧ a2 x∈a1.target) ↔ x∈a2.source
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx,(hTarget2.trans hTarget1.symm) ▸ a2.map_source hx⟩
  have hFunc : (F : E→E)=e2.symm ∘ e1:=by
    change (fun x => a2.symm (a1 x))=e2.symm ∘ e1
    rw [hFunc1,hInverse2]
    rfl
  have hInverse : (F.symm : E→E)=e1.symm ∘ e2:=by
    change (fun x => a1.symm (a2 x))=e1.symm ∘ e2
    rw [hFunc2,hInverse1]
    rfl
  have hFS1 : F.source⊆e1.source:=by
    intro x hx
    rw [hFS,hSource1] at hx
    exact hx.1
  have hFT2 : F.target⊆e2.source:=by
    intro x hx
    rw [hFT,hSource2] at hx
    exact hx.1
  have hCoordinate : MapsTo e1 F.source (ball (e1 P) r):=by
    intro x hx
    rw [hFS,hSource1] at hx
    exact hx.2
  have hCoordinate2 : MapsTo e2 F.target (ball (e1 P) r):=by
    intro x hx
    rw [hFT,hSource2] at hx
    exact hx.2
  have hPFs : P∈F.source:=by
    rw [hFS,hSource1]
    change P∈e1.source ∧ e1 P∈ball (e1 P) r
    exact ⟨hP1,mem_ball_self hr⟩
  have hPFt : P∈F.target:=by
    rw [hFT,hSource2]
    change P∈e2.source ∧ e2 P∈ball (e1 P) r
    refine ⟨hP2,?_⟩
    rw [←hPoint]
    exact mem_ball_self hr
  have hF : ContDiffOn ℝ ∞ F F.source:=by
    rw [hFunc]
    exact hei2.comp (he1.mono hFS1) (fun _ hx => hBall2 (hCoordinate hx))
  have hFi : ContDiffOn ℝ ∞ F.symm F.target:=by
    rw [hInverse]
    exact hei1.comp (he2.mono hFT2) (fun _ hx => hBall (hCoordinate2 hx))
  have hPhysMetric : EqOn g1 (pullbackMetric g2 F) F.source:=by
    intro x hx
    rw [hFunc]
    exact source_chart_transition_metric_of_pullback_eq e1 e2 he1 hei1 hei2
      g1 g2 hBall hBall2 hMetric (hFS1 hx) (hCoordinate hx)
  have hFixP : F P=P:=by
    rw [hFunc]
    change e2.symm (e1 P)=P
    rw [hPoint,e2.left_inv hP2]
  let U : Set E:=F.source∩e2.source
  refine ⟨F,hFunc,hInverse,hPFs,hPFt,hFixP,hFS1.trans he1Ω,hFT2.trans he2Ω,
    hF,hFi,hPhysMetric,U,F.open_source.inter e2.open_source,⟨hPFs,hP2⟩,
    subset_refl _,?_⟩
  intro x hx
  have hc:=hEqCharts ⟨hx.1,hFS1 hx.2.1,hx.2.2⟩
  rw [hFunc]
  change e2.symm (e1 x)=x
  rw [hc,e2.left_inv hx.2.2]

end WeightedCalderon.GreenSource
