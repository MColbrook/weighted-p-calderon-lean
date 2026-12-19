module

public import PairedSourceMetricExtension
public import SmoothSourceChartPhysicalGauge

/-! Actual physical coefficient extension at a new frontier contact of a known
region. Both paired source charts, both full Green germs, the finite Hessian
frame, the touching ball, the continued metric and the physical gauge map
are constructed. Physical Green and all compact-source agreement on W remain
explicit initialization inputs. Nonlinear backgrounds are actual smooth
noncritical solutions on the displayed regular region; their regularity is not
inferred in this geometric module. Reuse: the attributed checked Green/source
and physical gauge chain, actual compact-test equations and derivative locality.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Metric Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions Gradient InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_physical_coefficient_extension_from_regional_source_agreement
    (p : ℝ) (γ₁ γ₂ u₁ u₂ : CalderonN.X (m+1) → ℝ)
    (hn : 3 ≤ m+1) {Ω W : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (hW : IsOpen W)
    (hp : 1 < p)
    (hγ₁ : ContDiffOn ℝ ∞ γ₁ Ω) (hγ₂ : ContDiffOn ℝ ∞ γ₂ Ω)
    (hu₁ : ContDiffOn ℝ ∞ u₁ Ω) (hu₂ : ContDiffOn ℝ ∞ u₂ Ω)
    (hγ₁pos : ∀ x ∈ Ω, 0 < γ₁ x) (hγ₂pos : ∀ x ∈ Ω, 0 < γ₂ x)
    (hn₁ : ∀ x ∈ Ω, gradient u₁ x ≠ 0)
    (hn₂ : ∀ x ∈ Ω, gradient u₂ x ≠ 0)
    (heq₁ : ∀ φ : SmoothTest ⟨Ω,hΩ⟩,
      (∫ x : Y, ⟪flux p (γ₁ x) (gradient u₁ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    (heq₂ : ∀ φ : SmoothTest ⟨Ω,hΩ⟩,
      (∫ x : Y, ⟪flux p (γ₂ x) (gradient u₂ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm Ω (linearizedMetric p γ₁ (gradient u₁)) G₁) (hG₂ : CalderonN.GreenGerm Ω (linearizedMetric p γ₂ (gradient u₂)) G₂)
    (P : Y) (hP : P ∈ Ω) (hPW : P ∈ closure W)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (hKobsP : (Kobs : Set Y) ∈ 𝓝 P) (hPKcap : P ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth₁ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₁ f) Ω)
    (hSmooth₂ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₂ f) Ω)
    (hEq : ∀ f : 𝓓_{Kcap}(Y,ℝ),
      EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f) W)
    (hWeightEq : EqOn γ₁ γ₂ W) (hBackgroundEq : EqOn u₁ u₂ W)
    (hGreenEq : EqOn G₁ G₂ (CalderonN.OffDiagonal W))
    (hPoutside : P ∉ W) :
    ∃ (Q : Y) (r : ℝ), Q ∈ Ω ∧ Q ∈ closure W ∧ Q ∉ W ∧ 0 < r ∧
      ball Q r ⊆ Ω \ (Kcap : Set Y) ∧
      EqOn u₁ u₂ (ball Q r) ∧ EqOn γ₁ γ₂ (ball Q r) := by
  have hg₁ : CalderonN.SmoothMetric Ω (linearizedMetric p γ₁ (gradient u₁)) :=
    smoothMetric_linearized hΩ p hp γ₁ (gradient u₁) hγ₁
      (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u₁ hu₁) hγ₁pos hn₁
  have hg₂ : CalderonN.SmoothMetric Ω (linearizedMetric p γ₂ (gradient u₂)) :=
    smoothMetric_linearized hΩ p hp γ₂ (gradient u₂) hγ₂
      (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u₂ hu₂) hγ₂pos hn₂
  have hMetricEq : EqOn (linearizedMetric p γ₁ (gradient u₁)) (linearizedMetric p γ₂ (gradient u₂)) W := by
    intro x hx
    have huGerm : u₁ =ᶠ[𝓝 x] u₂ := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact hBackgroundEq hy
    have hgrad : gradient u₁ x = gradient u₂ x := huGerm.gradient_eq
    have hA : linearizedConductivity p γ₁ (gradient u₁) x =
        linearizedConductivity p γ₂ (gradient u₂) x := by
      ext i j
      change fluxDerivative p (γ₁ x) (gradient u₁ x) (EuclideanSpace.single j (1 : ℝ)) i =
        fluxDerivative p (γ₂ x) (gradient u₂ x) (EuclideanSpace.single j (1 : ℝ)) i
      rw [hWeightEq hx,hgrad]
    change conductivityMetric (linearizedConductivity p γ₁ (gradient u₁) x) =
      conductivityMetric (linearizedConductivity p γ₂ (gradient u₂) x)
    exact congrArg conductivityMetric hA
  obtain ⟨f,e₁,e₂,B,q,ρ,hP₁,hP₂,hΩ₁,hΩ₂,ht,hCoord₁,hCoord₂,he₁,hes₁,he₂,hes₂,
    hB,hBt,hqB,hqClosure,hqNot,hInvq,hDInvq,hPhysicalClosure,hPhysicalNot,
    hρ,hρB,hExt⟩ :=
    exists_metric_extension_from_regional_source_agreement hn hΩ hConn hW
      hg₁ hg₂ hG₁ hG₂ P hP hPW Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap
      hV hVne hVKcap hSmooth₁ hSmooth₂ hEq hMetricEq hGreenEq hPoutside
  have hChart : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source)) := by
    intro x hx
    ext i
    exact (hCoord₁ x hx.2.1 i).trans
      ((hEq (f i) hx.1).trans (hCoord₂ x hx.2.2 i).symm)
  obtain ⟨hInv,hMap₁,hMap₂,hTargets⟩ :=
    paired_chart_inverse_on_overlap e₁ e₂ W hChart
  let T₀ := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
  have hT₀ : IsOpen T₀ := e₁.isOpen_image_of_subset_source
    (hW.inter (e₁.open_source.inter e₂.open_source)) (fun x hx => hx.2.1)
  let T := T₀ ∩ ball q ρ
  have hT : IsOpen T := hT₀.inter isOpen_ball
  have hqT₀ : q ∈ closure T₀ := closure_mono inter_subset_left hqClosure
  have hqT : q ∈ closure T := sourceContact_mem_closure_inter hqT₀
    (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hKnown : EqOn u₁ u₂ (e₁.symm '' T) := by
    rintro x ⟨y,hy,rfl⟩
    exact hBackgroundEq (hMap₁ hy.1)
  obtain ⟨r,hr,hrSource,hrΩ,hId,huEq,hγEq⟩ :=
    physical_gauge_from_matched_source_chart_ball hn p hp ⟨Ω,hΩ⟩
      γ₁ γ₂ u₁ u₂ hγ₁ hγ₂ hu₁ hu₂ hγ₁pos hγ₂pos hn₁ hn₂ heq₁ heq₂
      e₁ e₂ (fun x hx => (hΩ₁ hx).1) (fun x hx => (hΩ₂ hx).1)
      he₁ hes₁ hes₂ q ρ hρ (hρB.trans hBt)
      (fun x hx => ht ▸ hBt (hρB hx)) hExt
      hT inter_subset_right hqT (hInv.mono inter_subset_left) hKnown
  exact ⟨e₁.symm q,r,(hΩ₁ (e₁.map_target (hBt hqB))).1,
    hPhysicalClosure,hPhysicalNot,hr,hrSource.trans hΩ₁,huEq,hγEq⟩

end WeightedCalderon.GreenSource
end
