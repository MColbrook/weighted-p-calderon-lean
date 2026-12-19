module

public import AnchoredCompactEstimate
public import SuperquadraticTestDensity
public import SmoothTestRestriction

/-! Actual local H1 restrictions extend continuously from compact smooth
zero-trace tests to the genuine superquadratic weighted completion on
exterior-accessible regular neighborhoods. The restriction estimate is
derived from the proved anchored value estimate and actual local tensor
ellipticity. Mathlib's dense linear extension constructs the operator.
No reconstruction or local coercivity conclusion is assumed.
New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : SmoothBoundedDomain (m + 1)) (c C N δ : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N) (hδ : 0 < δ)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (x₀ : Space (m + 1)) (hx₀ : x₀ ∉ closure (D.carrier : Set (Space (m + 1))))
    (V : Set (Space (m + 1))) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ accessibleFrom D.carrier a x₀)
    (hwindow : ∀ x ∈ (D.carrier : Set (Space (m + 1))) ∩ V, δ ≤ ‖a x‖)

local notation "M" => WeightedCompletion.weightedGradientClosure (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1)))) C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

include hc hN hδ ham hγlo hγhi hahi hx₀ hVc hVU hwindow in
 theorem exists_testRestriction_weighted_norm_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ φ : SmoothTest D.carrier,
      ‖testRestriction D V hV φ‖ ≤ B * ‖e φ‖ := by
  obtain ⟨B, hB, hvalue⟩ := AnchoredBall.exists_anchored_compact_test_bound
    D p c C N hp hc hC hN γ a hγm ham hγlo hγhi hahi x₀ hx₀ (closure V) hVc hVU
  let κ := uniformTensorLower p c δ N
  have hκ : 0 < κ := uniformTensorLower_pos p c δ N (by linarith) hc hδ hN
  let K := Real.sqrt (B + κ⁻¹)
  have hK : 0 < K := Real.sqrt_pos.mpr (add_pos hB (inv_pos.mpr hκ))
  refine ⟨K, hK, fun φ => ?_⟩
  have hv : (∫ x in V, (φ x)^2) ≤ B * ‖e φ‖^2 := by
    have hi : Integrable (fun x => (φ x)^2) volume := by
      have hm : MemLp (φ : Space (m + 1) → ℝ) 2 volume :=
        φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).mp hm
    have hs : (∫ x in V, (φ x)^2) ≤ ∫ x in closure V, (φ x)^2 :=
      setIntegral_mono_set hi.integrableOn (Eventually.of_forall (fun x => sq_nonneg _))
        (Eventually.of_forall subset_closure)
    exact hs.trans ((hvalue φ).trans_eq (by rw [norm_testEmbedding_sq]; rfl))
  have hg : (∫ x in V, ‖gradient (φ : Space (m + 1) → ℝ) x‖^2) ≤ κ⁻¹ * ‖e φ‖^2 := by
    have h := (AnchoredBall.test_local_gradient_energy_le_weighted D p c C δ N
      hp hc hC hδ hN γ a hγm ham hγlo hγhi hahi V hV.measurableSet hwindow φ).2
    exact h.trans_eq (by rw [norm_testEmbedding_sq]; rfl)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK.le (norm_nonneg _))).mp
  rw [norm_testRestriction_sq, mul_pow, Real.sq_sqrt (add_pos hB (inv_pos.mpr hκ)).le]
  nlinarith

 def localH1Representative : (M).toSubmodule →L[ℝ] H¹(V) :=
  (testRestriction D V hV).extendOfNorm e

include hc hN hδ ham hγlo hγhi hahi hx₀ hVc hVU hwindow in
 theorem localH1Representative_on_test (φ : SmoothTest D.carrier) :
    localH1Representative D C hp hC γ a hγm hγnonneg hγC ha V hV (e φ) =
      testRestriction D V hV φ := by
  obtain ⟨B, _, hB⟩ := exists_testRestriction_weighted_norm_bound
    D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
      x₀ hx₀ V hV hVc hVU hwindow
  exact LinearMap.extendOfNorm_eq
    (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha) ⟨B, hB⟩ φ

include hc hN hδ ham hγlo hγhi hahi hx₀ hVc hVU hwindow in
 theorem exists_localH1Representative_norm_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ z : (M).toSubmodule,
      ‖localH1Representative D C hp hC γ a hγm hγnonneg hγC ha V hV z‖ ≤ B * ‖z‖ := by
  obtain ⟨B, hB, hb⟩ := exists_testRestriction_weighted_norm_bound
    D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
      x₀ hx₀ V hV hVc hVU hwindow
  exact ⟨B, hB, LinearMap.norm_extendOfNorm_apply_le
    (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha) B hb⟩

end WeightedCalderon.SuperquadraticSource

end
