module
public import ExteriorNormalizedPower
public import GradientMoserEssentialBound

/-! True essential gradient bound from actual source-normalized moments.
The arbitrary B>=2 normalization is transported EXACTLY to the already
proved real finite-moment essential-bound theorem. The extra source-only
factor has a uniform normalized root; no infinite bound is postulated.
The downstream actual source recurrence supplies all displayed sequence
premises. Reuse attributed Analytic AI real Moser/asymptotic-moment proof;
new arbitrary-threshold transport Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter
open WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

 theorem normalized_size_eq_exterior_size (B p ε L r : ℝ) (hB : 0 < B) (a : E) :
    normalizedCappedPowerSize p ε L r a=
      (B/2)^(r/2)*exteriorNormalizedPowerSize B p ε L r a := by
  have hBp : B^(r/2) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have h2p : (2 : ℝ)^(r/2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  unfold normalizedCappedPowerSize exteriorNormalizedPowerSize
  rw [Real.div_rpow (by positivity : 0 ≤ 1+‖a‖^2) (by norm_num : (0 : ℝ) ≤ 2),
    Real.div_rpow hB.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.div_rpow (by positivity : 0 ≤ 1+‖a‖^2) hB.le]
  field_simp [hBp,h2p]
  <;> ring

 theorem ae_gradient_bound_of_exterior_moser_energies [IsFiniteMeasure μ]
    (B p ε L χ A : ℝ) (hB : 2 ≤ B) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (hχ : 1 < χ) (hA : 0 < A)
    {G : α → E} (hG : AEStronglyMeasurable G μ)
    (e : ℕ → ℝ) (he : ∀ j,1 ≤ e j)
    (hroot : ∀ j,(e j)^((χ^j)⁻¹) ≤ A)
    (hsize : ∀ j,Integrable (fun x => exteriorNormalizedPowerSize B p ε L
      (gradientMoserPower p χ j) (G x)) μ)
    (hbudget : ∀ j,(∫ x,exteriorNormalizedPowerSize B p ε L
      (gradientMoserPower p χ j) (G x) ∂μ) ≤ e j) :
    ∀ᵐ x ∂μ,‖G x‖ ≤ (2 : ℝ)^(1/2 : ℝ)*
      (((B/2)^cappedIterationBaseExponent p)*A)^((2*cappedIterationBaseExponent p)⁻¹) := by
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hB
  have hBase : 1 ≤ B/2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by linarith)
  have hBase0 : 0 < B/2 := by positivity
  have hβ := cappedIterationBaseExponent_pos p hp
  let c := fun j => (B/2)^(gradientMoserPower p χ j/2)
  let e2 := fun j => c j*e j
  have hc (j) : 1 ≤ c j := Real.one_le_rpow hBase (by
    have hr := gradientMoserPower_nonneg p χ hp hχ.le j
    linarith)
  have he2 (j) : 1 ≤ e2 j := by
    have hh := mul_le_mul (hc j) (he j) (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans (hc j))
    simpa only [one_mul,e2] using hh
  have hroot2 (j) : (e2 j)^((χ^j)⁻¹) ≤ (B/2)^cappedIterationBaseExponent p*A := by
    have hχj : 0 < χ^j := pow_pos (zero_lt_one.trans hχ) _
    have he0 : 0 ≤ e j := zero_le_one.trans (he j)
    have hc0 : 0 ≤ c j := zero_le_one.trans (hc j)
    have hexp : gradientMoserPower p χ j/2*(χ^j)⁻¹ ≤ cappedIterationBaseExponent p := by
      have hh := gradientMoserPower_add_base p χ j
      have hd : (gradientMoserPower p χ j/2)/(χ^j) ≤ cappedIterationBaseExponent p :=
        (div_le_iff₀ hχj).2 (by linarith)
      simpa only [div_eq_mul_inv] using hd
    have hfac : (c j)^((χ^j)⁻¹) ≤ (B/2)^cappedIterationBaseExponent p := by
      dsimp only [c]
      rw [← Real.rpow_mul hBase0.le]
      exact Real.rpow_le_rpow_of_exponent_le hBase hexp
    dsimp only [e2]
    rw [Real.mul_rpow hc0 he0]
    exact mul_le_mul hfac (hroot j) (Real.rpow_nonneg he0 _) (Real.rpow_nonneg hBase0.le _)
  have hsize2 (j) : Integrable (fun x => normalizedCappedPowerSize p ε L
      (gradientMoserPower p χ j) (G x)) μ := by
    apply ((hsize j).const_mul (c j)).congr
    exact Eventually.of_forall fun x => (normalized_size_eq_exterior_size B p ε L
      (gradientMoserPower p χ j) hB0 (G x)).symm
  have hbudget2 (j) : (∫ x,normalizedCappedPowerSize p ε L
      (gradientMoserPower p χ j) (G x) ∂μ) ≤ e2 j := by
    have hh := mul_le_mul_of_nonneg_left (hbudget j) (zero_le_one.trans (hc j))
    simpa only [normalized_size_eq_exterior_size B p ε L _ hB0,integral_const_mul,c,e2] using hh
  exact ae_gradient_bound_of_normalized_moser_energies p ε L χ
    ((B/2)^cappedIterationBaseExponent p*A) hp hε hε1 hL hχ
      (mul_pos (Real.rpow_pos_of_pos hBase0 _) hA) hG e2 he2 hroot2 hsize2 hbudget2

end WeightedCalderon.Extension
