module

public import NativeTensorDensityApproximation
public import NativeTensorDensityMollifiedAction

/-! Genuine native distribution tensor extensionality, for positive-dimensional Euclidean factors (including the source dimension n=2). Every test has CONSTRUCTED separable compact cutoffs. Its actual LF translation action is smooth by the derived finite-order Banach jet theorem; genuine double normalized-bump approximation recovers its original action from actual zero tensor regularizations. NO density, LF-convergence, integral-interchange, finite-order or desired equality certificate is assumed. Codex AI; its checked native compact test/family proofs and Mathlib Apache-2.0 bump/Haar/limit calculus are reused with attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n m : ℕ} [NeZero n] [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)
local notation "X" => E × F

theorem native_distribution_eq_zero_of_tensor_tests
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), ∀ f : 𝓓(U,ℝ), T (nativeTensorTest S U φ f) = 0) :
    T = 0 := by
  ext Ψ
  change T Ψ = 0
  obtain ⟨χ,ξ,hOne,hAtZero⟩ := exists_native_tensor_cutoffs_for_test S U Ψ
  let P : X → ℝ := fun a => T (nativeTensorTranslatedCutoffTest S U χ ξ Ψ a)
  have hP : ContDiff ℝ ∞ P := native_tensor_translated_cutoff_action_contDiff S U T χ ξ Ψ
  let φ : ℕ → ContDiffBump (0 : E) := fun k =>
    { rIn := ((1/2 : ℝ)^k)/2
      rOut := (1/2 : ℝ)^k
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  let ψ : ℕ → ContDiffBump (0 : F) := fun k =>
    { rIn := ((1/2 : ℝ)^k)/2
      rOut := (1/2 : ℝ)^k
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hpow : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 (0 : ℝ)) := hpow
  have hψ : Tendsto (fun k => (ψ k).rOut) atTop (𝓝 (0 : ℝ)) := hpow
  let Q : ℕ → ℝ := fun k => ∫ s : E, (φ k).normed volume s *
    (∫ t : F, (ψ k).normed volume t * P (-s,-t))
  have hQzero (k : ℕ) : Q k = 0 := by
    have hz := native_tensor_annihilator_double_translated_action_zero
      S U T hT χ ξ Ψ
      ((φ k).normed volume) ((φ k).contDiff_normed (μ := (volume : Measure E)))
        ((φ k).hasCompactSupport_normed (μ := (volume : Measure E)))
      ((ψ k).normed volume) ((ψ k).contDiff_normed (μ := (volume : Measure F)))
        ((ψ k).hasCompactSupport_normed (μ := (volume : Measure F)))
    have hneg (s : E) (t : F) : -(s,t) = (-s,-t) := rfl
    simpa only [Q,P,hneg,mul_assoc,integral_const_mul] using hz
  have hLimit : Tendsto Q atTop (𝓝 (P (0,0))) :=
    native_tensor_density_double_mollification_tendsto P hP φ ψ hφ hψ
  have hQ : Q = (fun _ => (0 : ℝ)) := funext hQzero
  rw [hQ] at hLimit
  have hPzero : P (0,0) = 0 := tendsto_nhds_unique hLimit tendsto_const_nhds
  change T (nativeTensorTranslatedCutoffTest S U χ ξ Ψ (0 : X)) = 0 at hPzero
  rw [hAtZero] at hPzero
  exact hPzero

theorem native_distribution_eq_of_tensor_tests
    (S : Opens E) (U : Opens F) (T₁ T₂ : 𝓓'(nativeProductDomain S U,ℝ))
    (h : ∀ φ : 𝓓(S,ℝ), ∀ f : 𝓓(U,ℝ),
      T₁ (nativeTensorTest S U φ f) = T₂ (nativeTensorTest S U φ f)) : T₁ = T₂ := by
  have hz : T₁-T₂ = 0 := native_distribution_eq_zero_of_tensor_tests S U (T₁-T₂) (by
    intro φ f
    change T₁ (nativeTensorTest S U φ f) - T₂ (nativeTensorTest S U φ f) = 0
    exact sub_eq_zero.mpr (h φ f))
  exact sub_eq_zero.mp hz

end WeightedCalderon.DistributionRegularity
end
