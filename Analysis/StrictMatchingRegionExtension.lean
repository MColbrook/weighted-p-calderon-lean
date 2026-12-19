module

public import RegionalSourcePhysicalExtension
public import GreenAgreementContinuation
public import MetricGreenGermRestriction

/-! Strict enlargement of a genuine connected matching region. Actual
coefficient/background equality on the new physical ball is constructed by
the paired Green/Hessian/touching-ball/gauge proof. The union is genuinely
connected, and actual SAME-metric scalar UCP extends Green agreement across
the entire union, including cross pairs. Actual ordinary cap-source agreement
is then derived from those Green integrals. No maximal-region or global
uniqueness conclusion is assumed or asserted.
Author: Codex AI. Reuses the attributed checked source, gauge and scalar
Carleman UCP chain and Mathlib connected unions/closure contact. -/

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

theorem linearizedMetric_eqOn_of_open_background_weight_agreement
    {U : Set Y} (hU : IsOpen U) (p : ℝ) (γ₁ γ₂ u₁ u₂ : Y → ℝ)
    (hWeight : EqOn γ₁ γ₂ U) (hBackground : EqOn u₁ u₂ U) :
    EqOn (linearizedMetric p γ₁ (gradient u₁))
      (linearizedMetric p γ₂ (gradient u₂)) U := by
  intro x hx
  have huGerm : u₁ =ᶠ[𝓝 x] u₂ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hBackground hy
  have hgrad : gradient u₁ x = gradient u₂ x := huGerm.gradient_eq
  have hA : linearizedConductivity p γ₁ (gradient u₁) x =
      linearizedConductivity p γ₂ (gradient u₂) x := by
    ext i j
    change fluxDerivative p (γ₁ x) (gradient u₁ x) (EuclideanSpace.single j (1 : ℝ)) i =
      fluxDerivative p (γ₂ x) (gradient u₂ x) (EuclideanSpace.single j (1 : ℝ)) i
    rw [hWeight hx,hgrad]
  change conductivityMetric (linearizedConductivity p γ₁ (gradient u₁) x) =
    conductivityMetric (linearizedConductivity p γ₂ (gradient u₂) x)
  exact congrArg conductivityMetric hA

theorem exists_strict_matching_region_extension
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
    (hKobsP : (Kobs : Set Y) ∈ 𝓝 P)
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth₁ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₁ f) Ω)
    (hSmooth₂ : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞ (compactKernelPotential K G₂ f) Ω)
    (hWeightEq : EqOn γ₁ γ₂ W) (hBackgroundEq : EqOn u₁ u₂ W)
    (hGreenEq : EqOn G₁ G₂ (CalderonN.OffDiagonal W))
    (hPoutside : P ∉ W)
    (hWconn : IsConnected W) (hWΩ : W ⊆ Ω) (hCapW : (Kcap : Set Y) ⊆ W) :
    ∃ E : Set Y, IsOpen E ∧ IsConnected E ∧ W ⊆ E ∧ E ⊆ Ω ∧
      EqOn γ₁ γ₂ E ∧ EqOn u₁ u₂ E ∧
      EqOn G₁ G₂ (CalderonN.OffDiagonal E) ∧
      (∀ f : 𝓓_{Kcap}(Y,ℝ),
        EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f) E) ∧
      ∃ Q : Y, Q ∈ E ∧ Q ∉ W := by
  have hPKcap : P ∉ (Kcap : Set Y) := fun h => hPoutside (hCapW h)
  have hSourceKnown : ∀ f : 𝓓_{Kcap}(Y,ℝ),
      EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f) W :=
    fun f => compact_kernel_potential_eqOn_of_green_eqOn hGreenEq Kcap hCapW f
  obtain ⟨Q,r,hQΩ,hQClosure,hQNot,hr,hBall,huNew,hγNew⟩ :=
    exists_physical_coefficient_extension_from_regional_source_agreement
      p γ₁ γ₂ u₁ u₂ hn hΩ hConn hW hp hγ₁ hγ₂ hu₁ hu₂ hγ₁pos hγ₂pos hn₁ hn₂ heq₁ heq₂
      hG₁ hG₂ P hP hPW Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap
      hV hVne hVKcap hSmooth₁ hSmooth₂ hSourceKnown hWeightEq hBackgroundEq hGreenEq hPoutside
  let E := W ∪ ball Q r
  have hE : IsOpen E := hW.union isOpen_ball
  obtain ⟨x,hxB,hxW⟩ := mem_closure_iff_nhds.mp hQClosure (ball Q r) (ball_mem_nhds Q hr)
  have hEConn : IsConnected E :=
    hWconn.union ⟨x,hxW,hxB⟩ (Metric.isConnected_ball hr)
  have hEΩ : E ⊆ Ω := union_subset hWΩ (hBall.trans sdiff_subset)
  have hγE : EqOn γ₁ γ₂ E := fun y hy => hy.elim (fun h => hWeightEq h) (fun h => hγNew h)
  have huE : EqOn u₁ u₂ E := fun y hy => hy.elim (fun h => hBackgroundEq h) (fun h => huNew h)
  have hMetricE := linearizedMetric_eqOn_of_open_background_weight_agreement
    hE p γ₁ γ₂ u₁ u₂ hγE huE
  have hg₁ := smoothMetric_linearized hΩ p hp γ₁ (gradient u₁) hγ₁
    (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u₁ hu₁) hγ₁pos hn₁
  have hg₂ := smoothMetric_linearized hΩ p hp γ₂ (gradient u₂) hγ₂
    (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u₂ hu₂) hγ₂pos hn₂
  have hg₁E : CalderonN.SmoothMetric E (linearizedMetric p γ₁ (gradient u₁)) :=
    ⟨fun i j => (hg₁.1 i j).mono hEΩ,fun y hy => hg₁.2 y (hEΩ hy)⟩
  have hg₂E : CalderonN.SmoothMetric E (linearizedMetric p γ₂ (gradient u₂)) :=
    ⟨fun i j => (hg₂.1 i j).mono hEΩ,fun y hy => hg₂.2 y (hEΩ hy)⟩
  have hGreenE := greenGerm_eqOn_offDiagonal_of_open_matching (by omega : 2 ≤ m+1)
    hE hEConn hW hWconn subset_union_left hg₁E hg₂E
    (greenGerm_restrict_open hE hEΩ hG₁) (greenGerm_restrict_open hE hEΩ hG₂)
    hMetricE hGreenEq
  refine ⟨E,hE,hEConn,subset_union_left,hEΩ,hγE,huE,hGreenE,?_,Q,?_,hQNot⟩
  · intro f
    exact compact_kernel_potential_eqOn_of_green_eqOn hGreenE Kcap
      (hCapW.trans subset_union_left) f
  · exact Or.inr (mem_ball_self hr)

end WeightedCalderon.GreenSource
end
