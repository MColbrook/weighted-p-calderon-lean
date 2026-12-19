module

public import BareGreenCompactPotentials
public import PhysicalComponentSourceContinuation

/-! Actual global continuation with compact-potential smoothness derived
from genuine bare Green germs. The real initial physical matching and
nonlinear PDE hypotheses remain visible. The second-background global
noncriticality is proved from its actual C1 regular component.
Reuse: independently checked bare-Green source smoothness, genuine
global source/frame/gauge continuation and physical component completion.
Their BSD-3-Clause OpenAICalderon / Apache-2.0 Mathlib/PDEAtlas and
project AI attribution is retained. New assembly: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Metric Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions Gradient InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem global_agreement_of_bareGreen_smooth_noncritical_backgrounds
    (p : ℝ) (γ₁ γ₂ u₁ u₂ : Y → ℝ)
    (hn : 3 ≤ m+1) {Ω O : Set Y}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (hO : IsOpen O) (hOConn : IsConnected O) (hOΩ : O ⊆ Ω)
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
    (hG₁ : CalderonN.GreenGerm Ω (linearizedMetric p γ₁ (gradient u₁)) G₁)
    (hG₂ : CalderonN.GreenGerm Ω (linearizedMetric p γ₂ (gradient u₂)) G₂)
    (Kcap : Compacts Y) (hCapO : (Kcap : Set Y) ⊆ O)
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty) (hVKcap : V ⊆ (Kcap : Set Y))
    (hWeightKnown : EqOn γ₁ γ₂ O) (hBackgroundKnown : EqOn u₁ u₂ O)
    (hGreenKnown : EqOn G₁ G₂ (CalderonN.OffDiagonal O)) :
    EqOn γ₁ γ₂ Ω ∧ EqOn u₁ u₂ Ω ∧ EqOn G₁ G₂ (CalderonN.OffDiagonal Ω) ∧
      ∀ f : 𝓓_{Kcap}(Y,ℝ),
        EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f) Ω := by
  have hg₁ := smoothMetric_linearized hΩ p hp γ₁ (gradient u₁) hγ₁
    (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u₁ hu₁) hγ₁pos hn₁
  have hg₂ := smoothMetric_linearized hΩ p hp γ₂ (gradient u₂) hγ₂
    (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u₂ hu₂) hγ₂pos hn₂
  exact global_agreement_of_smooth_noncritical_backgrounds_with_green_initialization
    p γ₁ γ₂ u₁ u₂ hn hΩ hConn hO hOConn hOΩ hp
    hγ₁ hγ₂ hu₁ hu₂ hγ₁pos hγ₂pos hn₁ hn₂ heq₁ heq₂ hG₁ hG₂
    Kcap hCapO hV hVne hVKcap
    (fun K hK f => ordinary_compact_kernel_potential_smooth_of_bareGreenGerm
      (by omega) hΩ hg₁ hG₁ K hK f)
    (fun K hK f => ordinary_compact_kernel_potential_smooth_of_bareGreenGerm
      (by omega) hΩ hg₂ hG₂ K hK f)
    hWeightKnown hBackgroundKnown hGreenKnown

theorem global_agreement_from_bareGreen_second_regular_component
    (p : ℝ) (γ₁ γ₂ u₁ u₂ : Y → ℝ)
    (hn : 3 ≤ m+1) (Ω : TopologicalSpace.Opens Y)
    (hConn : IsConnected (Ω : Set Y)) (hp : 1 < p)
    (hγ₁ : ContDiffOn ℝ ∞ γ₁ (Ω : Set Y))
    (hγ₂ : ContDiffOn ℝ ∞ γ₂ (Ω : Set Y))
    (hu₁ : ContDiffOn ℝ ∞ u₁ (Ω : Set Y))
    (hu₂ : ContDiffOn ℝ 1 u₂ (Ω : Set Y))
    (hγ₁pos : ∀ x ∈ Ω, 0 < γ₁ x) (hγ₂pos : ∀ x ∈ Ω, 0 < γ₂ x)
    (hn₁ : ∀ x ∈ Ω, gradient u₁ x ≠ 0)
    (heq₁ : ∀ φ : SmoothTest Ω,
      (∫ x : Y, ⟪flux p (γ₁ x) (gradient u₁ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    (heq₂ : ∀ φ : SmoothTest Ω,
      (∫ x : Y, ⟪flux p (γ₂ x) (gradient u₂ x), gradient (φ : Y → ℝ) x⟫_ℝ) = 0)
    (seed : Ω) (hSeed : gradient u₂ seed ≠ 0)
    (hu₂Reg : ContDiffOn ℝ ∞ u₂ (sourceRegularComponent Ω u₂ seed))
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm (sourceRegularComponent Ω u₂ seed)
      (linearizedMetric p γ₁ (gradient u₁)) G₁)
    (hG₂ : CalderonN.GreenGerm (sourceRegularComponent Ω u₂ seed)
      (linearizedMetric p γ₂ (gradient u₂)) G₂)
    {O : Set Y} (hO : IsOpen O) (hOConn : IsConnected O)
    (hOReg : O ⊆ sourceRegularComponent Ω u₂ seed)
    (Kcap : Compacts Y) (hCapO : (Kcap : Set Y) ⊆ O)
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty) (hVKcap : V ⊆ (Kcap : Set Y))
    (hWeightKnown : EqOn γ₁ γ₂ O) (hBackgroundKnown : EqOn u₁ u₂ O)
    (hGreenKnown : EqOn G₁ G₂ (CalderonN.OffDiagonal O)) :
    EqOn γ₁ γ₂ (Ω : Set Y) ∧ EqOn u₁ u₂ (Ω : Set Y) ∧
      EqOn (gradient u₁) (gradient u₂) (Ω : Set Y) ∧
      (∀ x ∈ Ω, gradient u₂ x ≠ 0) ∧
      EqOn G₁ G₂ (CalderonN.OffDiagonal (Ω : Set Y)) ∧
      ∀ f : 𝓓_{Kcap}(Y,ℝ),
        EqOn (compactKernelPotential Kcap G₁ f) (compactKernelPotential Kcap G₂ f)
          (Ω : Set Y) := by
  let C := sourceRegularComponent Ω u₂ seed
  have hC : IsOpen C := sourceRegularComponent_isOpen Ω u₂ hu₂ seed
  have hCΩ : C ⊆ Ω := sourceRegularComponent_subset Ω u₂ seed
  have hn₂C : ∀ x ∈ C,gradient u₂ x ≠ 0 := by
    rintro x ⟨y,hy,rfl⟩
    exact (connectedComponentIn_subset {z : Ω | gradient u₂ z ≠ 0} seed) hy
  have hg₁ := smoothMetric_linearized hC p hp γ₁ (gradient u₁) (hγ₁.mono hCΩ)
    ((NonlinearRegularity.gradient_contDiffOn_infty (Ω : Set Y) Ω.isOpen u₁ hu₁).mono hCΩ)
    (fun x hx => hγ₁pos x (hCΩ hx)) (fun x hx => hn₁ x (hCΩ hx))
  have hg₂ := smoothMetric_linearized hC p hp γ₂ (gradient u₂) (hγ₂.mono hCΩ)
    (NonlinearRegularity.gradient_contDiffOn_infty C hC u₂ hu₂Reg)
    (fun x hx => hγ₂pos x (hCΩ hx)) hn₂C
  exact global_agreement_from_actual_second_regular_component
    p γ₁ γ₂ u₁ u₂ hn Ω hConn hp hγ₁ hγ₂ hu₁ hu₂ hγ₁pos hγ₂pos hn₁
    heq₁ heq₂ seed hSeed hu₂Reg hG₁ hG₂ hO hOConn hOReg
    Kcap hCapO hV hVne hVKcap
    (fun K hK f => ordinary_compact_kernel_potential_smooth_of_bareGreenGerm
      (by omega) hC hg₁ hG₁ K hK f)
    (fun K hK f => ordinary_compact_kernel_potential_smooth_of_bareGreenGerm
      (by omega) hC hg₂ hG₂ K hK f)
    hWeightKnown hBackgroundKnown hGreenKnown

end WeightedCalderon.GreenSource
end
