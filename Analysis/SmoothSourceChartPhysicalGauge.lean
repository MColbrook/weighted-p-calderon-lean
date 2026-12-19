module

public import SmoothSourceChartMetricTransition
public import PhysicalGaugeOverlap

/-! Convert equality of actual metrics in paired source charts on a genuine
chart ball into physical nonlinear gauge identity near a closure contact.
The transition map and its isometry are proved from the chart identities.
Actual nonlinear compact-test equations are restricted without replacing them
by a supplied harmonicity or matching conclusion.
Reuse: attributed physical open-overlap gauge lemma, actual inverse-function
charts, Mathlib connected images and compact tests. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Metric Set
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Gradient InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem nonlinear_compact_test_equation_mono
    (Ω U : TopologicalSpace.Opens Y) (hUΩ : (U : Set Y) ⊆ Ω)
    (p : ℝ) (γ u : Y → ℝ)
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x : Y, ⟪flux p (γ x) (gradient u x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0) :
    ∀ φ : SmoothTest U,
      (∫ x : Y, ⟪flux p (γ x) (gradient u x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0 := by
  intro φ
  let ψ : SmoothTest Ω :=
    ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hUΩ⟩
  exact heq ψ

theorem physical_gauge_from_matched_source_chart_ball
    (hn : 3 ≤ m+1) (p : ℝ) (hp : 1 < p)
    (Ω : TopologicalSpace.Opens Y)
    (γ₁ γ₂ u₁ u₂ : Y → ℝ)
    (hγ₁ : ContDiffOn ℝ ∞ γ₁ (Ω : Set Y))
    (hγ₂ : ContDiffOn ℝ ∞ γ₂ (Ω : Set Y))
    (hu₁ : ContDiffOn ℝ ∞ u₁ (Ω : Set Y))
    (hu₂ : ContDiffOn ℝ ∞ u₂ (Ω : Set Y))
    (hγ₁pos : ∀ x ∈ Ω, 0 < γ₁ x) (hγ₂pos : ∀ x ∈ Ω, 0 < γ₂ x)
    (hn₁ : ∀ x ∈ Ω, gradient u₁ x ≠ 0)
    (hn₂ : ∀ x ∈ Ω, gradient u₂ x ≠ 0)
    (heq₁ : ∀ φ : SmoothTest Ω,
      (∫ x : Y, ⟪flux p (γ₁ x) (gradient u₁ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    (heq₂ : ∀ φ : SmoothTest Ω,
      (∫ x : Y, ⟪flux p (γ₂ x) (gradient u₂ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    (e₁ e₂ : OpenPartialHomeomorph Y Y)
    (hΩ₁ : e₁.source ⊆ Ω) (hΩ₂ : e₂.source ⊆ Ω)
    (he₁ : ContDiffOn ℝ ∞ e₁ e₁.source)
    (hes₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (hes₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target)
    (q : Y) (ρ : ℝ) (hρ : 0 < ρ)
    (hB₁ : ball q ρ ⊆ e₁.target) (hB₂ : ball q ρ ⊆ e₂.target)
    (hmetric : EqOn
      (CalderonN.pullbackMetric (linearizedMetric p γ₁ (gradient u₁)) e₁.symm)
      (CalderonN.pullbackMetric (linearizedMetric p γ₂ (gradient u₂)) e₂.symm)
      (ball q ρ))
    {T : Set Y} (hT : IsOpen T) (hTB : T ⊆ ball q ρ)
    (hqT : q ∈ closure T) (hInv : EqOn e₁.symm e₂.symm T)
    (hKnown : EqOn u₁ u₂ (e₁.symm '' T)) :
    ∃ r : ℝ, 0 < r ∧ ball (e₁.symm q) r ⊆ e₁.source ∧
      ball (e₁.symm q) r ⊆ Ω ∧
      EqOn (e₂.symm ∘ e₁) id (ball (e₁.symm q) r) ∧
      EqOn u₁ u₂ (ball (e₁.symm q) r) ∧
      EqOn γ₁ γ₂ (ball (e₁.symm q) r) := by
  obtain ⟨a,hs,ht,ha,hai,haf,has⟩ :=
    restrict_smooth_chart_to_open_target e₁ he₁ hes₁ isOpen_ball hB₁
  let Vs : TopologicalSpace.Opens Y := ⟨a.source,a.open_source⟩
  let Ut : TopologicalSpace.Opens Y := ⟨e₂.source,e₂.open_source⟩
  have hVsEq : (Vs : Set Y) = e₁.source ∩ e₁ ⁻¹' ball q ρ := hs
  have hVsSrc : (Vs : Set Y) ⊆ e₁.source := fun x hx => (hVsEq ▸ hx).1
  have hVsB : MapsTo e₁ (Vs : Set Y) (ball q ρ) := fun x hx => (hVsEq ▸ hx).2
  have hVsΩ : (Vs : Set Y) ⊆ Ω := hVsSrc.trans hΩ₁
  have hImage : e₁.symm '' ball q ρ = (Vs : Set Y) := by
    rw [show (Vs : Set Y) = a.source from rfl,hs]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨e₁.map_target (hB₁ hy),?_⟩
      change e₁ (e₁.symm y) ∈ ball q ρ
      rwa [e₁.right_inv (hB₁ hy)]
    · intro hx
      exact ⟨e₁ x,hx.2,e₁.left_inv hx.1⟩
  have hconn : IsConnected (Vs : Set Y) := by
    rw [← hImage]
    exact (Metric.isConnected_ball hρ).image e₁.symm
      (hes₁.continuousOn.mono hB₁)
  let F : Y → Y := e₂.symm ∘ e₁
  have hF : ContDiffOn ℝ ∞ F (Vs : Set Y) :=
    hes₂.comp (he₁.mono hVsSrc) (fun x hx => hB₂ (hVsB hx))
  have hMap : MapsTo F (Vs : Set Y) (Ut : Set Y) :=
    fun x hx => e₂.map_target (hB₂ (hVsB hx))
  have hm : EqOn (linearizedMetric p γ₁ (gradient u₁))
      (CalderonN.pullbackMetric (linearizedMetric p γ₂ (gradient u₂)) F)
      (Vs : Set Y) :=
    fun x hx => source_chart_transition_metric_of_pullback_eq e₁ e₂ he₁ hes₁ hes₂
      _ _ hB₁ hB₂ hmetric (hVsSrc hx) (hVsB hx)
  let O : Set Y := e₁.symm '' T
  have hO : IsOpen O :=
    e₁.symm.isOpen_image_of_subset_source hT (hTB.trans hB₁)
  have hOV : O ⊆ Vs := by
    rintro x ⟨y,hy,rfl⟩
    rw [← hImage]
    exact ⟨y,hTB hy,rfl⟩
  have hId : EqOn F id O := by
    rintro x ⟨y,hy,rfl⟩
    change e₂.symm (e₁ (e₁.symm y)) = e₁.symm y
    rw [e₁.right_inv (hB₁ (hTB hy))]
    exact (hInv hy).symm
  have hqB : q ∈ ball q ρ := mem_ball_self hρ
  have hPV : e₁.symm q ∈ Vs := by
    change e₁.symm q ∈ (Vs : Set Y)
    rw [← hImage]
    exact ⟨q,hqB,rfl⟩
  have hPO : e₁.symm q ∈ closure O :=
    mem_closure_image (hes₁.continuousOn.continuousAt
      (e₁.open_target.mem_nhds (hB₁ hqB))) hqT
  obtain ⟨r,hr,hrVs,hFr,hur,hγr⟩ :=
    physical_gauge_eq_near_open_overlap (by omega : 2 < m+1) p hp Vs Ut hconn
      γ₁ γ₂ u₁ u₂ (hγ₁.mono hVsΩ) (hγ₂.mono hΩ₂)
      (hu₁.mono hVsΩ) (hu₂.mono hΩ₂)
      (fun x hx => hγ₁pos x (hVsΩ hx)) (fun x hx => hγ₂pos x (hΩ₂ hx))
      (fun x hx => hn₁ x (hVsΩ hx)) (fun x hx => hn₂ x (hΩ₂ hx))
      (nonlinear_compact_test_equation_mono Ω Vs hVsΩ p γ₁ u₁ heq₁)
      (nonlinear_compact_test_equation_mono Ω Ut hΩ₂ p γ₂ u₂ heq₂)
      F hF hMap hm O hO hOV hId hKnown (e₁.symm q) hPV hPO
  exact ⟨r,hr,hrVs.trans hVsSrc,hrVs.trans hVsΩ,hFr,hur,hγr⟩

end WeightedCalderon.GreenSource
end
