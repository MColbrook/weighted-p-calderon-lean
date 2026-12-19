module
public import AnnularChartActualTransfer
public import AnnularChartNormalization
public import Proof.CalderonN.CheckedLocalExtension

/-! The complete harmonic-chart metric-extension theorem from actual annular
Green data. Adapted from pinned OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc (BSD-3-Clause), with its actual proved
coercivity theorem reused. No coercivity or uniform-transfer certificate is an
input here. Native distribution data imply the weak germ in a separate adapter.
AI adaptation: Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set
open scoped ContDiff
theorem localMetricExtension
    {n : ℕ} (hn : 3 ≤ n)
    {Ω W : Set (X n)} (hΩ : IsOpen Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    (hside : ContainsSmoothSide Ω W)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothMetric Ω g₁) (hg₂ : SmoothMetric Ω g₂)
    (hchart₁ : HarmonicCoordinates Ω g₁) (hchart₂ : HarmonicCoordinates Ω g₂)
    {G₁ G₂ : X n × X n → ℝ} (hG₁ : AnnularGreenGerm Ω g₁ G₁) (hG₂ : AnnularGreenGerm Ω g₂ G₂)
    (hmetric : EqOn g₁ g₂ W) (hgreen : EqOn G₁ G₂ (OffDiagonal W))
    {m : ℕ} {u₁ u₂ : Fin m → X n → ℝ}
    (hu₁ : ∀ a, Harmonic Ω g₁ (u₁ a)) (hu₂ : ∀ a, Harmonic Ω g₂ (u₂ a))
    (hpairs : ∀ a, EqOn (u₁ a) (u₂ a) W) (hspan : HessianSpanning g₁ u₁) :
    ∃ r > 0, Metric.ball (0 : X n) r ⊆ Ω ∧ EqOn g₁ g₂ (Metric.ball 0 r) := by
  letI : NeZero n := ⟨by omega⟩
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact localMetricExtension_of_normalized 0
    (normalizedLocalMetricExtension_of_coercivity (normal := 0) hn (CalderonN.coercivity hn))
    hΩ hW hWΩ hside hg₁ hg₂ hchart₁ hchart₂ hG₁ hG₂ hmetric hgreen hu₁ hu₂ hpairs hspan

end WeightedCalderon.GreenSource
