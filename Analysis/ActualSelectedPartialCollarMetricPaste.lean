module
public import ActualCollarMeasuredMetricExterior
public import PhysicalLocalCollarMetricRepresentation
import Mathlib.Tactic
/-! Actual measured wave data produce the literal smooth SPD normal
paste for the SAME physical partial map used in exterior H1 transport.
The source normal family is already selected. Every metric normal jet
is derived for its actual charts by the accepted wave-to-jet theorem;
the homeomorphism representation preserves true local metric germs.
No desired jet/matching/glued-smoothness certificate is supplied.
Codex AI; attributed actual measured normal
jets, covariant physical paste and local metric germ calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.InterfaceGluing
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local notation "Y" => X (m+1)

theorem actual_selected_partial_collar_metric_paste_of_wave_rapid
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
        sourceBoundarySharedNormalEndpoint (A := B) F₂ (conductivityMetricField A₂) q) :
    let M := physicalNormalPaste (D.carrier : Set Y)
      (pullbackMetric (conductivityMetricField A₂) Φ) (conductivityMetricField A₁)
    SmoothMetric Φ.source M ∧
      EqOn M (pullbackMetric (conductivityMetricField A₂) Φ)
        (Φ.source∩(D.carrier : Set Y)) ∧
      EqOn (conductivityMetricField A₁) M (Φ.source \ (D.carrier : Set Y)) := by
  classical
  dsimp only
  obtain ⟨H,hEq,hEqInv,hH,hHi⟩ :=
    exists_actual_local_collar_homeomorphism_representation Φ hΦ hΦi
  have hPointH : ∀ q∈(univ : Set (frontier (D.carrier : Set Y)))×ˢIoo (-δ) δ,
      physicalCollarTransition H
        (sourceBoundarySharedNormalEndpoint (A := B) F₁ (conductivityMetricField A₁) q)=
        sourceBoundarySharedNormalEndpoint (A := B) F₂ (conductivityMetricField A₂) q :=
    fun q hq => (hEq (hImage (mem_image_of_mem _ hq))).trans (hPoint q hq)
  obtain ⟨M₁,M₂,_hM₁,hM₂,_hSmooth₁,hSmooth₂,_hInside,_hOutside⟩ :=
    actual_shared_collar_common_exterior_of_wave_rapid D hn B he hs
      A₁ A₂ hA₁ hA₂ hEll₁ hEll₂ hRapid H Φ.open_source Φ.open_target hH hHi
      F₁ F₂ hFlow₁ hFlow₂ P δ hδ hImage hPointH
  let M := physicalNormalPaste (D.carrier : Set Y)
    (pullbackMetric (conductivityMetricField A₂) Φ) (conductivityMetricField A₁)
  have hPullback := actual_metric_pullback_eq_on_of_local_map_eq Φ.source Φ.open_source
    (physicalCollarTransition H) Φ hEq (conductivityMetricField A₂)
  have hSame : EqOn M M₂ Φ.source := by
    intro x hx
    rw [hM₂]
    by_cases hxΩ : x∈(D.carrier : Set Y)
    · simpa [M,physicalNormalPaste,hxΩ] using (hPullback hx).symm
    · simp [M,physicalNormalPaste,hxΩ]
  refine ⟨actual_smoothMetric_of_open_agreement Φ.source M₂ M hSmooth₂ hSame,?_,?_⟩
  · intro x hx
    simp [M,physicalNormalPaste,hx.2]
  · intro x hx
    simp [M,physicalNormalPaste,hx.2]

end WeightedCalderon.GreenSource
