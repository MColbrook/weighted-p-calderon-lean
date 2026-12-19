module
public import ActualSelectedMeasuredMetricExtension
public import ExteriorSmoothMetricCoerciveForm
import Mathlib.Tactic
/-! The SAME selected physical normal collar and actual measured wave data construct both original-coordinate exterior metric forms, their literal divergence representatives and actual coercivity. Second-coordinate inverse extension preserves the original interior metric and yields the true exterior pullback equality. No desired matching, coefficient realization or coercivity certificate is supplied; selected geometric/Poincare inputs are constructed by the source variational geometry factory. Codex AI; attributed exact measured paste/inverse extension/native forms reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.InterfaceGluing WeightedCalderon.PhysicalExterior
open MeasureTheory
open scoped ContDiff ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local notation "Y" => X (m+1)

theorem exists_actual_selected_measured_exterior_metric_forms
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set Y))
    (he : ∀ i,ContDiff ℝ ∞ (fun z => (B.chart i) z))
    (hs : ∀ i,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
    (A₁ A₂ : MetricField (m+1))
    (hA₁ : SmoothMetric univ A₁) (hA₂ : SmoothMetric univ A₂)
    {β₁ β₂ : ℝ}
    (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) β₁)
    (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) β₂)
    (hRapid : PhysicalMatrixWaveRapid D A₁ A₂ hA₁ hA₂ hEll₁ hEll₂)
    (Φ : OpenPartialHomeomorph Y Y)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦi : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (F₁ F₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1)) {r₁ r₂ : ℝ}
    (hFlow₁ : GeodesicFlowOn (fun _ => conductivityMetricField A₁)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set Y)) r₁ F₁)
    (hFlow₂ : GeodesicFlowOn (fun _ => conductivityMetricField A₂)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set Y)) r₂ F₂)
    (P : ∀ x : frontier (D.carrier : Set Y),SourceNormalChartPair (A := B)
      (conductivityMetricField A₁) (conductivityMetricField A₂) F₁ F₂ x)
    (δ : ℝ) (hδ : 0<δ)
    (hImage : sourceBoundarySharedNormalEndpoint (A := B) F₁ (conductivityMetricField A₁) ''
      ((univ : Set (frontier (D.carrier : Set Y)))×ˢIoo (-δ) δ)⊆Φ.source)
    (hPoint : ∀ q∈(univ : Set (frontier (D.carrier : Set Y)))×ˢIoo (-δ) δ,
      Φ (sourceBoundarySharedNormalEndpoint (A := B) F₁ (conductivityMetricField A₁) q)=
        sourceBoundarySharedNormalEndpoint (A := B) F₂ (conductivityMetricField A₂) q)
    (hSide : ∀ x∈Φ.source,Φ x∈(D.carrier : Set Y) ↔ x∈(D.carrier : Set Y))
    (L : OpenPartialHomeomorph Y Y)
    (hL : ContDiff ℝ ∞ L) (hLi : ContDiff ℝ ∞ L.symm)
    (hLSb : Bornology.IsBounded L.source) (hLTb : Bornology.IsBounded L.target)
    (hClS : closure L.source⊆Φ.source) (hClT : closure L.target⊆Φ.target)
    (hEq : EqOn L Φ L.source)
    (hOut : Disjoint L.source (closure (D.carrier : Set Y)))
    [Boundary.C1ExtensionAtlas (m+1) L.source]
    [Boundary.C1ExtensionAtlas (m+1) L.target]
    (S₁ S₂ : Set Y)
    (hP₁ : ∃ C : ℝ,0<C ∧ ∀ u : partialDirichletH1 ⟨L.source,L.open_source⟩ S₁,
      ‖u‖≤C*‖wkpGradientCLM (u : H1SpaceOn (m+1) L.source)‖)
    (hP₂ : ∃ C : ℝ,0<C ∧ ∀ u : partialDirichletH1 ⟨L.target,L.open_target⟩ S₂,
      ‖u‖≤C*‖wkpGradientCLM (u : H1SpaceOn (m+1) L.target)‖) :
    ∃ (W : Set Y) (G : MetricField (m+1)),
      IsOpen W ∧ closure L.target⊆W ∧ W⊆Φ.target ∧ SmoothMetric univ G ∧
      EqOn G (pullbackMetric
        (physicalNormalPaste (D.carrier : Set Y)
          (pullbackMetric (conductivityMetricField A₂) Φ) (conductivityMetricField A₁))
        Φ.symm) W ∧
      EqOn G (conductivityMetricField A₂) (W∩(D.carrier : Set Y)) ∧
      EqOn (conductivityMetricField A₁) (pullbackMetric G Φ) L.source ∧
      EqOn (conductivityMetricField A₁) (pullbackMetric G L) L.source ∧
    ∃ (b₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ L.source)
      (b₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ L.target),
      (∀ i j,(b₁ i j : Y→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) L.source]
          (fun x => divergenceCoeff (conductivityMetricField A₁) x i j)) ∧
      (∀ i j,(b₂ i j : Y→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) L.target]
          (fun x => divergenceCoeff G x i j)) ∧
      AESymmetricCoefficient b₁ ∧ AESymmetricCoefficient b₂ ∧
      IsCoercive (exteriorMatrixForm ⟨L.source,L.open_source⟩ S₁ b₁) ∧
      IsCoercive (exteriorMatrixForm ⟨L.target,L.open_target⟩ S₂ b₂) := by
  obtain ⟨W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hExterior⟩ :=
    exists_actual_selected_measured_inverse_metric_extension D hn B he hs
      A₁ A₂ hA₁ hA₂ hEll₁ hEll₂ hRapid Φ hΦ hΦi F₁ F₂
      hFlow₁ hFlow₂ P δ hδ hImage hPoint
      (closure L.target) hLTb.isCompact_closure hClT hSide
  have hMetricPhi : EqOn (conductivityMetricField A₁) (pullbackMetric G Φ) L.source := by
    intro x hx
    have hxPhi := hClS (subset_closure hx)
    have hxNot : x∉(D.carrier : Set Y) :=
      fun hi => Set.disjoint_left.mp hOut hx (subset_closure hi)
    have hxTarget : Φ x∈L.target := by
      rw [←hEq hx]
      exact L.map_source hx
    exact hExterior ⟨⟨hxPhi,hxNot⟩,hKW (subset_closure hxTarget)⟩
  have hPullback := actual_metric_pullback_eq_on_of_local_map_eq
    L.source L.open_source L Φ hEq G
  have hMetricL : EqOn (conductivityMetricField A₁) (pullbackMetric G L) L.source :=
    fun x hx => (hMetricPhi hx).trans (hPullback hx).symm
  have hg₁ : SmoothMetric univ (conductivityMetricField A₁) :=
    smoothMetric_conductivity A₁ hA₁.1 hA₁.2
  obtain ⟨b₁,hRep₁,hSym₁,hCoercive₁⟩ :=
    exists_actual_smooth_metric_coercive_exterior_form
      ⟨L.source,L.open_source⟩ hLSb S₁ (conductivityMetricField A₁) hg₁ hP₁
  obtain ⟨b₂,hRep₂,hSym₂,hCoercive₂⟩ :=
    exists_actual_smooth_metric_coercive_exterior_form
      ⟨L.target,L.open_target⟩ hLTb S₂ G hG hP₂
  exact ⟨W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hMetricPhi,hMetricL,
    b₁,b₂,hRep₁,hRep₂,hSym₁,hSym₂,hCoercive₁,hCoercive₂⟩

end WeightedCalderon.GreenSource
