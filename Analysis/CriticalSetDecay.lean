module

public import RemainderCoercivity
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual critical-set remainder control

Source: the singular-range critical-set estimate in the variational limit
proof of `weighted_p_calderon.tex`. This uses the exact critical density,
actual restricted measures, genuine integrability, and positivity of the
remainder outside the critical set. It assumes no convergence conclusion.
-/

@[expose] public section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact critical-set p-energy control by the actual total second
remainder. The set may be any measurable subset of the critical set. -/
theorem critical_set_energy_bound (p c t : ℝ) (hp : 1 < p) (hc : 0 < c) (ht : t ≠ 0)
    (γ : X → ℝ) (a b : X → E) (Z : Set X)
    (hγ : ∀ᵐ x ∂μ, c ≤ γ x) (hcritical : ∀ᵐ x ∂μ.restrict Z, a x = 0)
    (hb : Integrable (fun x => ‖b x‖ ^ p) μ)
    (hF : Integrable (fun x => secondRemainder p (γ x) t (a x) (b x)) μ) :
    (2 * c / p) * |t| ^ (p - 2) * (∫ x in Z, ‖b x‖ ^ p ∂μ) ≤
      ∫ x, secondRemainder p (γ x) t (a x) (b x) ∂μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ secondRemainder p (γ x) t (a x) (b x) := by
    filter_upwards [hγ] with x hx
    exact secondRemainder_nonneg p (γ x) t hp (lt_of_lt_of_le hc hx) _ _
  have hpoint : ∀ᵐ x ∂μ.restrict Z,
      ((2 * c / p) * |t| ^ (p - 2)) * ‖b x‖ ^ p ≤
        secondRemainder p (γ x) t (a x) (b x) := by
    filter_upwards [hcritical, ae_restrict_of_ae hγ] with x hax hγx
    rw [hax, secondRemainder_at_zero p (γ x) t hp ht]
    have hcoef : 0 ≤ (2 / p) * (|t| ^ (p - 2) * ‖b x‖ ^ p) :=
      mul_nonneg (div_nonneg (by norm_num) hp0.le)
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _) (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      _ = ((2 / p) * (|t| ^ (p - 2) * ‖b x‖ ^ p)) * c := by ring
      _ ≤ ((2 / p) * (|t| ^ (p - 2) * ‖b x‖ ^ p)) * γ x :=
        mul_le_mul_of_nonneg_left hγx hcoef
      _ = _ := by ring
  have hfirst := integral_mono_ae
    ((hb.mono_measure Measure.restrict_le_self).const_mul ((2 * c / p) * |t| ^ (p - 2)))
    (hF.mono_measure Measure.restrict_le_self) hpoint
  rw [integral_const_mul] at hfirst
  have hsecond : (∫ x in Z, secondRemainder p (γ x) t (a x) (b x) ∂μ) ≤
      ∫ x, secondRemainder p (γ x) t (a x) (b x) ∂μ :=
    integral_mono_measure Measure.restrict_le_self hnonneg hF
  exact hfirst.trans hsecond

/-- The critical-set estimate in its decay form, with the exact positive
power `|t|^(2−p)` appearing in the manuscript's singular argument. -/
theorem critical_set_energy_le (p c t : ℝ) (hp : 1 < p) (hc : 0 < c) (ht : t ≠ 0)
    (γ : X → ℝ) (a b : X → E) (Z : Set X)
    (hγ : ∀ᵐ x ∂μ, c ≤ γ x) (hcritical : ∀ᵐ x ∂μ.restrict Z, a x = 0)
    (hb : Integrable (fun x => ‖b x‖ ^ p) μ)
    (hF : Integrable (fun x => secondRemainder p (γ x) t (a x) (b x)) μ) :
    (∫ x in Z, ‖b x‖ ^ p ∂μ) ≤ (p / (2 * c)) * |t| ^ (2 - p) *
      (∫ x, secondRemainder p (γ x) t (a x) (b x) ∂μ) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let A : ℝ := (2 * c / p) * |t| ^ (p - 2)
  let L : ℝ := (p / (2 * c)) * |t| ^ (2 - p)
  have hbound := critical_set_energy_bound p c t hp hc ht γ a b Z hγ hcritical hb hF
  change A * (∫ x in Z, ‖b x‖ ^ p ∂μ) ≤ _ at hbound
  have hL : 0 ≤ L := mul_nonneg
    (div_nonneg hp0.le (mul_pos (by norm_num) hc).le) (Real.rpow_nonneg (abs_nonneg t) _)
  have hpower : |t| ^ (2 - p) * |t| ^ (p - 2) = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr ht), show (2 - p) + (p - 2) = 0 by ring, Real.rpow_zero]
  have hcoeff : L * A = 1 := by
    calc
      _ = ((p / (2 * c)) * (2 * c / p)) * (|t| ^ (2 - p) * |t| ^ (p - 2)) := by
        dsimp [L, A]
        ring
      _ = 1 := by rw [hpower]; field_simp [ne_of_gt hc, ne_of_gt hp0]
  have hscaled := mul_le_mul_of_nonneg_left hbound hL
  rw [← mul_assoc, hcoeff, one_mul] at hscaled
  exact hscaled

/-- The critical p-energy of an actual sequence tends to zero when its
actual nonlinear second remainders stay bounded and `1<p<2`. -/
theorem tendsto_critical_set_energy (p c M : ℝ) (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c)
    (γ : X → ℝ) (a : X → E) (Z : Set X)
    (hγ : ∀ᵐ x ∂μ, c ≤ γ x) (hcritical : ∀ᵐ x ∂μ.restrict Z, a x = 0)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (b : ℕ → X → E) (hb : ∀ n, Integrable (fun x => ‖b n x‖ ^ p) μ)
    (hF : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x) (b n x)) μ)
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ) ≤ M) :
    Tendsto (fun n => ∫ x in Z, ‖b n x‖ ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have habs : Tendsto (fun n => |τ n|) atTop (𝓝 0) := by simpa using hτ.abs
  have hpower := habs.rpow_const_nhds_zero (sub_pos.mpr hp2)
  have hmajorant : Tendsto (fun n => (p / (2 * c)) * |τ n| ^ (2 - p) * M) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hpower.const_mul (p / (2 * c))).mul_const M
  have hnonneg (n : ℕ) : 0 ≤ ∫ x in Z, ‖b n x‖ ^ p ∂μ :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hupper (n : ℕ) : (∫ x in Z, ‖b n x‖ ^ p ∂μ) ≤
      (p / (2 * c)) * |τ n| ^ (2 - p) * M := by
    have hfirst := critical_set_energy_le p c (τ n) hp hc (hτne n) γ a (b n) Z
      hγ hcritical (hb n) (hF n)
    have hscale : 0 ≤ (p / (2 * c)) * |τ n| ^ (2 - p) := mul_nonneg
      (div_nonneg hp0.le (mul_pos (by norm_num) hc).le) (Real.rpow_nonneg (abs_nonneg _) _)
    exact hfirst.trans (mul_le_mul_of_nonneg_left (hbound n) hscale)
  exact squeeze_zero hnonneg hupper hmajorant

/-- Strong critical-set Lp decay, expressed by the actual finite Lp
seminorm. Finiteness is proved by the given genuine Lp membership. -/
theorem tendsto_critical_set_Lp (p c M : ℝ) (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c)
    (γ : X → ℝ) (a : X → E) (Z : Set X)
    (hγ : ∀ᵐ x ∂μ, c ≤ γ x) (hcritical : ∀ᵐ x ∂μ.restrict Z, a x = 0)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (b : ℕ → X → E) (hb : ∀ n, MemLp (b n) (ENNReal.ofReal p) μ)
    (hF : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x) (b n x)) μ)
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ) ≤ M) :
    Tendsto (fun n => (eLpNorm (b n) (ENNReal.ofReal p) (μ.restrict Z)).toReal) atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hpenn : ENNReal.ofReal p ≠ 0 := by positivity
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have hbi (n : ℕ) : Integrable (fun x => ‖b n x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (hb n).integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have henergy := tendsto_critical_set_energy p c M hp hp2 hc γ a Z hγ hcritical
    τ hτne hτ b hbi hF hbound
  have hrestrict (n : ℕ) : MemLp (b n) (ENNReal.ofReal p) (μ.restrict Z) :=
    (hb n).mono_measure Measure.restrict_le_self
  let B : ℕ → Lp E (ENNReal.ofReal p) (μ.restrict Z) :=
    fun n => (hrestrict n).toLp (b n)
  have hB (n : ℕ) : B n =ᵐ[μ.restrict Z] b n := (hrestrict n).coeFn_toLp
  have hnorm (n : ℕ) : ‖B n‖ = (eLpNorm (b n) (ENNReal.ofReal p) (μ.restrict Z)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hB n)]
  have hnormPow (n : ℕ) : ‖B n‖ ^ p = ∫ x in Z, ‖b n x‖ ^ p ∂μ := by
    rw [← EllipticPdes.PLap.integral_norm_rpow_eq hp (B n)]
    apply integral_congr_ae
    filter_upwards [hB n] with x hx
    rw [hx]
  have hpow : Tendsto (fun n => ‖B n‖ ^ p) atTop (𝓝 0) := by
    have heq : (fun n => ‖B n‖ ^ p) = (fun n => ∫ x in Z, ‖b n x‖ ^ p ∂μ) := funext hnormPow
    rw [heq]
    exact henergy
  have hroot := hpow.rpow_const_nhds_zero (one_div_pos.mpr hp0)
  have hrootEq (n : ℕ) : (‖B n‖ ^ p) ^ (1 / p) = ‖B n‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpne, Real.rpow_one]
  have hrootFun : (fun n => (‖B n‖ ^ p) ^ (1 / p)) = (fun n => ‖B n‖) := funext hrootEq
  rw [hrootFun] at hroot
  have heq : (fun n => (eLpNorm (b n) (ENNReal.ofReal p) (μ.restrict Z)).toReal) =
      (fun n => ‖B n‖) := funext (fun n => (hnorm n).symm)
  rw [heq]
  exact hroot

end WeightedCalderon
