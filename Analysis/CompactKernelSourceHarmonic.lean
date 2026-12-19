module

public import CompactKernelSourceFamily

/-! Actual ordinary-source Green potentials are harmonic off the true compact
source support. The metric density is removed by the genuine reciprocal
source equivalence; no harmonic-potential certificate is an input.
Reuses the separately checked local Green harmonicity and source-density
proofs, with pinned BSD-3-Clause OpenAICalderon Laplace germ calculus.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem ordinary_compactPotential_eq_metric_inverse_source
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω) (f : 𝓓_{K}(Y,ℝ)) :
    EqOn
      (compactKernelPotential K (metricVolumeTransposeKernel g G)
        ((metricDensitySourceEquiv hΩ hg K hKΩ).symm f))
      (compactKernelPotential K G f) Ω := by
  intro x hx
  have h := metric_compact_kernel_potential_eq_density_source hΩ hg hG K hKΩ
    ((metricDensitySourceEquiv hΩ hg K hKΩ).symm f) x hx
  change compactKernelPotential K (metricVolumeTransposeKernel g G)
      ((metricDensitySourceEquiv hΩ hg K hKΩ).symm f) x =
    compactKernelPotential K G
      (metricDensitySourceEquiv hΩ hg K hKΩ
        ((metricDensitySourceEquiv hΩ hg K hKΩ).symm f)) x at h
  simpa only [LinearEquiv.apply_symm_apply] using h

theorem ordinary_compactPotential_laplace_zero_off_compact
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (P : Y) (hP : P ∈ Ω) (hPK : P ∉ (K : Set Y))
    (f : 𝓓_{K}(Y,ℝ)) :
    CalderonN.laplace g (compactKernelPotential K G f) P = 0 := by
  have he := ordinary_compactPotential_eq_metric_inverse_source hΩ hg hG K hKΩ f
  have hm := localGreen_compactPotential_laplace_zero_off_compact hΩ hg hG
    K hKΩ P hP hPK ((metricDensitySourceEquiv hΩ hg K hKΩ).symm f)
  exact (CalderonN.laplace_congrOn hΩ (fun _ _ => rfl) he hP).symm.trans hm

theorem ordinary_compactPotential_harmonic_off_compact
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω) (f : 𝓓_{K}(Y,ℝ))
    (hf : ContDiffOn ℝ ∞ (compactKernelPotential K G f) Ω) :
    CalderonN.Harmonic (Ω \ (K : Set Y)) g (compactKernelPotential K G f) :=
  ⟨hf.mono sdiff_subset, fun x hx =>
    ordinary_compactPotential_laplace_zero_off_compact hΩ hg hG K hKΩ x hx.1 hx.2 f⟩

end WeightedCalderon.GreenSource
end
