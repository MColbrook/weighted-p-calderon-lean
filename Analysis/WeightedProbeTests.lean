module

public import SuperquadraticTestDensity
public import SmoothNegativeProbe

/-! Genuine smooth probe tests in the actual weighted-gradient completion.
The chain rule and the actual L2 inner product give a firm energy bound.
The final Hilbert estimate turns an actual nonpositive source pairing into
strong convergence of the probe embeddings. No weak compactness, global
H1 scalar, inverse positivity or Green certificate is assumed.
Reuse: Mathlib calculus/L2 and the attributed actual test embedding;
SmoothNegativeProbe, Codex AI. New bridge:
Codex AI. -/

set_option autoImplicit false
set_option quotPrecheck false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem tsupport_comp_probe_subset {n : ℕ} (f : Space n → ℝ)
    (ψ : ℝ → ℝ) (hψ0 : ψ 0 = 0) : tsupport (ψ ∘ f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  change ψ (f x) ≠ 0 at hx
  change f x ≠ 0
  intro hz
  exact hx (hz ▸ hψ0)

 def smoothProbeTest {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0)
    (φ : SmoothTest Ω) : SmoothTest Ω :=
  ⟨ψ ∘ (φ : Space n → ℝ),hψ.comp φ.contDiff,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_probe_subset (φ : Space n → ℝ) ψ hψ0),
    (tsupport_comp_probe_subset (φ : Space n → ℝ) ψ hψ0).trans φ.tsupport_subset⟩

 theorem smoothProbeTest_gradient {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0)
    (φ : SmoothTest Ω) (x : Space n) :
    gradient (smoothProbeTest Ω ψ hψ hψ0 φ : Space n → ℝ) x =
      deriv ψ (φ x) • gradient (φ : Space n → ℝ) x := by
  apply (InnerProductSpace.toDual ℝ (Space n)).injective
  rw [toDual_gradient,map_smul,toDual_gradient]
  have hd := ((hψ.differentiable (by simp) (φ x)).hasDerivAt).comp_hasFDerivAt x
    ((φ.contDiff.differentiable (by simp) x).hasFDerivAt)
  exact hd.fderiv

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

 theorem smoothProbeTest_energy_bound
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0)
    (hslope : ∀ t, 0 ≤ deriv ψ t ∧ deriv ψ t ≤ 1) (φ : SmoothTest D.carrier) :
    ‖e (smoothProbeTest D.carrier ψ hψ hψ0 φ)‖^2 ≤
      ⟪e φ,e (smoothProbeTest D.carrier ψ hψ hψ0 φ)⟫_ℝ := by
  let w := e (smoothProbeTest D.carrier ψ hψ hψ0 φ)
  rw [← real_inner_self_eq_norm_sq]
  change ⟪w.val,w.val⟫_ℝ ≤ ⟪(e φ).val,w.val⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) w.val w.val)
    (L2.integrable_inner (𝕜 := ℝ) (e φ).val w.val)
  filter_upwards [coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ,
    coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
      (smoothProbeTest D.carrier ψ hψ hψ0 φ)] with x hx hw
  rw [hx,hw,smoothProbeTest_gradient]
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
  have hs := hslope (φ x)
  have hss : deriv ψ (φ x) * deriv ψ (φ x) ≤ deriv ψ (φ x) := by nlinarith
  have hn : 0 ≤ ⟪tensorSqrt p (γ x) (a x) (gradient (φ : Space (m+1) → ℝ) x),
      tensorSqrt p (γ x) (a x) (gradient (φ : Space (m+1) → ℝ) x)⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hss hn]

 theorem norm_probe_le_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z x w : H) (hw : ‖w‖^2 ≤ ⟪x,w⟫_ℝ) (hz : ⟪z,w⟫_ℝ ≤ 0) :
    ‖w‖ ≤ ‖x-z‖ := by
  have hi := real_inner_le_norm (x-z) w
  rw [inner_sub_left] at hi
  have hsq : ‖w‖^2 ≤ ‖x-z‖ * ‖w‖ := by linarith
  by_cases h0 : w = 0
  · simp only [h0,norm_zero]; exact norm_nonneg _
  · have hn := norm_pos_iff.mpr h0
    nlinarith

end WeightedCalderon.SuperquadraticSource
