module

public import NativeSuperlevelMeasure

/-!
# Actual higher-Lq norms control true superlevel measures

A genuine Lq class and its actual lower height on a measurable set bound
the two-over-q power of that set's real measure. The proof constructs a
real indicator Lq class and compares native norms. A separate exact real
power calculation yields the superlinear measure form for q>2. These
lemmas use true measurable sets and actual integral norms, without a
supplied tail or convergence certificate.
Author: Codex AI; reuse Mathlib Lp indicator norms.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem height_sq_mul_measure_rpow_le_eLpNorm_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (g : X → ℝ) (hg : MemLp g q μ) (E : Set X) (hE : MeasurableSet E)
    (b : ℝ) (hb : 0 < b) (hbound : ∀ᵐ x ∂μ, x ∈ E → b ≤ ‖g x‖) :
    b^2 * μ.real E^(2/q.toReal) ≤ (eLpNorm g q μ).toReal^2 := by
  classical
  letI : Fact (1 ≤ q) := ⟨le_trans (by norm_num : (1 : ENNReal) ≤ 2) hq2⟩
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0 : ENNReal) < 2).trans_le hq2)
  let G : Lp ℝ q μ := hg.toLp g
  let H : Lp ℝ q μ := indicatorConstLp q hE (measure_ne_top μ E) b
  have hH : (H : X → ℝ) =ᵐ[μ] E.indicator (fun _ => b) := indicatorConstLp_coeFn
  have hnorm : ‖H‖ ≤ ‖G‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hH,hg.coeFn_toLp,hbound] with x hx hgx hbnd
    rw [hx,hgx]
    by_cases hxe : x ∈ E
    · rw [indicator_of_mem hxe,Real.norm_eq_abs,abs_of_pos hb]
      exact hbnd hxe
    · rw [indicator_of_notMem hxe,norm_zero]
      exact norm_nonneg _
  have hnormH : ‖H‖ = b*μ.real E^(1/q.toReal) := by
    rw [norm_indicatorConstLp hq0 hqtop]
    simp only [Real.norm_eq_abs,abs_of_pos hb,one_div]
  have hnormG : ‖G‖ = (eLpNorm g q μ).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hg.coeFn_toLp]
  have hs := pow_le_pow_left₀ (norm_nonneg H) hnorm 2
  rw [hnormH,hnormG,mul_pow] at hs
  have hp : (μ.real E^(1/q.toReal))^2 = μ.real E^(2/q.toReal) := by
    have hh := Real.rpow_mul_natCast (show 0 ≤ μ.real E from measureReal_nonneg) (1/q.toReal) 2
    norm_num only [Nat.cast_ofNat] at hh
    rw [← hh]
    congr 1
    ring
  rwa [hp] at hs

theorem superlinear_measure_bound_of_height_rpow {a e D b q : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hD : 0 ≤ D) (hb : 0 < b) (hq : 0 < q)
    (hbound : b^2*a^(2/q) ≤ D*e) :
    a ≤ (D/b^2)^(q/2)*e^(q/2) := by
  have hbase0 : a^(2/q) ≤ D*e/b^2 := (le_div_iff₀ (sq_pos_of_pos hb)).mpr (by nlinarith only [hbound])
  have hbase : a^(2/q) ≤ (D/b^2)*e := hbase0.trans_eq (by ring)
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hbase (by positivity : 0 ≤ q/2)
  have heq : (2/q)*(q/2) = 1 := by field_simp [hq.ne']
  rw [← Real.rpow_mul ha,heq,Real.rpow_one,Real.mul_rpow (div_nonneg hD (sq_nonneg _)) he] at hp
  exact hp


end WeightedCalderon.CriticalRegularity
