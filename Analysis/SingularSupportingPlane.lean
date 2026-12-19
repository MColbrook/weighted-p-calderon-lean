module

public import SingularSupportingCoefficients
public import LpDualPairing

/-!
# Actual singular supporting-plane lower limits

The weak fields are the actual Lp gradients. The dual-exponent coefficients
are proved strong limits of the actual flux quotients, and Mathlib's actual
Holder integral pairs them with weak Lp limits. A bounded regular test gives
the sharp tangent-quadratic lower inequality. This is not a postulated
lower semicontinuity or a uniform PDE gradient bound.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [IsFiniteMeasure μ]

theorem integrable_singular_regular_test_weight (p C δ M : ℝ)
    (hp2 : p < 2) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 0 < M)
    (γ : X → ℝ) (a v : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hvm : AEStronglyMeasurable v μ) (hγ : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂μ, γ x ≤ C) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ M)
    (hwindow : ∀ᵐ x ∂μ, v x = 0 ∨ δ ≤ ‖a x‖) :
    Integrable (fun x => γ x * ‖a x‖ ^ (p - 2) * ‖v x‖ ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun x => γ x * ‖a x‖ ^ (p - 2) * ‖v x‖ ^ 2) μ :=
    ((hγm.aemeasurable.mul (ham.norm.aemeasurable.pow_const (p - 2))).mul
      (hvm.norm.aemeasurable.pow_const (2 : ℕ))).aestronglyMeasurable
  apply (integrable_const (C * δ ^ (p - 2) * M ^ 2)).mono' hmeas
  filter_upwards [hγ, hγhi, hv, hwindow] with x hγx hγhi_x hvx hwx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ γ x * ‖a x‖ ^ (p - 2) * ‖v x‖ ^ 2)]
  rcases hwx with hv0 | halo
  · simp only [hv0, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  · have hpow := Real.rpow_le_rpow_of_nonpos hδ halo (sub_neg.mpr hp2).le
    have hsq : ‖v x‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (v x)]
    exact mul_le_mul (mul_le_mul hγhi_x hpow (Real.rpow_nonneg (norm_nonneg _) _) hC)
      hsq (sq_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hδ.le _))

theorem singular_regular_test_le_cost_limit
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p)]
    {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    (C δ M R ℓ : ℝ) (hp : 1 < p) (hp2 : p < 2) (hq : 1 < q)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 0 < M)
    (γ : X → ℝ) (a : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hγpos : ∀ᵐ x ∂μ, 0 < γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (b : ℕ → Lp E (ENNReal.ofReal p) μ) (b₀ : Lp E (ENNReal.ofReal p) μ)
    (hbound : ∀ n, ‖b n‖ ≤ R)
    (hweak : ∀ L : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ),
      Tendsto (fun n => L (b n)) l (𝓝 (L b₀)))
    (hFi : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x) (b n x)) μ)
    (hcost : Tendsto (fun n => ∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ) l (𝓝 ℓ))
    (v : Lp E (ENNReal.ofReal p) μ) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ M)
    (hwindow : ∀ᵐ x ∂μ, v x = 0 ∨ δ ≤ ‖a x‖) :
    2 * (∫ x, ⟪b₀ x, fluxDerivative p (γ x) (a x) (v x)⟫_ℝ ∂μ) -
      (∫ x, ⟪v x, fluxDerivative p (γ x) (a x) (v x)⟫_ℝ ∂μ) ≤ ℓ := by
  let L := LpDualPairing.innerLpPairing (μ := μ) (E := E)
    (P := ENNReal.ofReal p) (Q := ENNReal.ofReal q)
  have hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x := hγpos.mono fun _ hx => hx.le
  obtain ⟨F, G, hFae, hGae, hFlim⟩ := exists_Lq_singular_supporting_coefficients p C δ M hp2 hq hC hδ hM
    γ a v hγm ham (Lp.memLp v).aestronglyMeasurable hγnonneg hγhi hv hwindow τ hτne hτ
  have hdual := L.continuous.tendsto G |>.comp (hFlim.mono_left hl)
  have hpair := LpDualPairing.tendsto_dual_apply_of_scalar_weak hdual hweak R
    (Eventually.of_forall hbound)
  have hself : Tendsto (fun n => L (F n) v) l (𝓝 (L G v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (L G)).comp hdual
  have hcritical : ∀ᵐ x ∂μ, a x = 0 → v x = 0 := by
    filter_upwards [hwindow] with x hwx hax
    rcases hwx with hvx | halo
    · exact hvx
    · rw [hax, norm_zero] at halo
      linarith
  have hweighted := integrable_singular_regular_test_weight p C δ M hp2 hC hδ hM
    γ a v hγm ham (Lp.memLp v).aestronglyMeasurable hγnonneg hγhi hv hwindow
  have hτNE : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hτne⟩
  have hfixed := ((tendsto_integral_secondRemainder_singular p hp hp2 γ a v
    hγm ham (Lp.memLp v).aestronglyMeasurable hγpos hcritical hweighted).comp hτNE).mono_left hl
  have hsum := hfixed.add (hpair.sub hself)
  have hlower : ∀ᶠ n in l,
      (∫ x, secondRemainder p (γ x) (τ n) (a x) (v x) ∂μ) + (L (F n) (b n) - L (F n) v) ≤
        ∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ := by
    filter_upwards [hFae.filter_mono hl] with n hn
    have hvi := secondRemainder_integrable_singular p (τ n) hp hp2 (hτne n) γ a v
      hγm ham (Lp.memLp v).aestronglyMeasurable hγpos hcritical hweighted
    have hpi := LpDualPairing.integrable_inner (F n) (b n - v)
    have hpoint : ∀ᵐ x ∂μ,
        secondRemainder p (γ x) (τ n) (a x) (v x) + ⟪F n x, (b n - v) x⟫_ℝ ≤
          secondRemainder p (γ x) (τ n) (a x) (b n x) := by
      filter_upwards [hγpos, hn, Lp.coeFn_sub (b n) v] with x hγx hFx hsub
      simp only [Pi.sub_apply] at hsub
      rw [hFx, hsub, real_inner_comm]
      exact secondRemainder_supporting_plane p (γ x) (τ n) hp hγx (hτne n) _ _ _
    have hi := integral_mono_ae (hvi.add hpi) (hFi n) hpoint
    simp only [Pi.add_apply] at hi
    rw [integral_add hvi hpi, ← LpDualPairing.innerLpPairing_apply, map_sub] at hi
    exact hi
  have hres := le_of_tendsto_of_tendsto hsum hcost hlower
  have hGvalue (w : Lp E (ENNReal.ofReal p) μ) :
      L G w = 2 * (∫ x, ⟪w x, fluxDerivative p (γ x) (a x) (v x)⟫_ℝ ∂μ) := by
    rw [LpDualPairing.innerLpPairing_apply, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hGae] with x hx
    rw [hx, real_inner_smul_left, real_inner_comm]
  rw [hGvalue b₀, hGvalue v] at hres
  linarith

end WeightedCalderon

end
