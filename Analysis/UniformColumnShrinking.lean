module

public import UniformColumnFunctional
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! True local L1, rather than a false pole L2 assertion, is sufficient
for the bounded shrinking-source integral limit. The actual compact
support, actual Lebesgue atomlessness and proved column integrability
supply dominated convergence in every positive dimension, including two.
The DCT step adapts NativeCapGreenKernel's residual argument,
Cârstea/Oksanen, OpenAI Calderon 606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause. New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
local notation "Kern" => uniformGreenKernel (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "column" => uniformGreenColumnIntegral (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 theorem uniformGreenColumnIntegral_tendsto_zero (q : Space (m+1)) (hq : q ∈ Ω)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (Space (m+1))))
    (f : ℕ → SmoothTest Ω) (hfs : ∀ k, tsupport (f k : Space (m+1) → ℝ) ⊆ K)
    (B : ℝ) (hbound : ∀ k y, |f k y| ≤ B)
    (hzero : ∀ y ≠ q, ∀ᶠ k : ℕ in atTop, f k y = 0) :
    Tendsto (fun k => column q hq (f k)) atTop (𝓝 0) := by
  have hI := uniformGreenKernel_integrable_on_compact (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq K hK hKΩ
  have hμ : (domainMeasure Ω).restrict K = SobolevSpace.domainMeasure (m+1) K := by
    rw [domainMeasure,Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr hKΩ]
  have heq (k : ℕ) : column q hq (f k) =
      ∫ y, Kern (q,y) * f k y ∂SobolevSpace.domainMeasure (m+1) K := by
    change (∫ y, Kern (q,y) * f k y ∂domainMeasure Ω) = _
    calc
      _ = ∫ y in K, Kern (q,y) * f k y ∂domainMeasure Ω := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hy (hfs k hs)),mul_zero]
      _ = _ := by rw [hμ]
  have hAE : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) K, y ≠ q := by simp [ae_iff]
  have hT : Tendsto (fun k => ∫ y, Kern (q,y) * f k y ∂SobolevSpace.domainMeasure (m+1) K)
      atTop (𝓝 0) := by
    rw [← integral_zero (μ := SobolevSpace.domainMeasure (m+1) K) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun y => B*|Kern (q,y)|)
    · exact fun k => hI.aestronglyMeasurable.mul (f k).continuous.aestronglyMeasurable
    · exact hI.abs.const_mul B
    · intro k
      filter_upwards with y
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbound k y) (abs_nonneg _)
    · filter_upwards [hAE] with y hy
      exact tendsto_const_nhds.congr' ((hzero y hy).mono fun k hk => by
        change (0 : ℝ) = Kern (q,y) * f k y
        rw [hk,mul_zero])
  exact hT.congr fun k => (heq k).symm

end WeightedCalderon.GreenSource
end
