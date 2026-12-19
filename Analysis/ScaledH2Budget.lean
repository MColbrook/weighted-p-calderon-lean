module

public import UniformH2Budget

/-!
# Exact semiclassical scaling of the quantitative H2 energy polynomial

The unscaled Lipschitz bound may be L/h. The forcing and H1 state bounds
may be F/h² and M/h. Multiplication by h⁴ leaves the five nonnegative
energy terms with factors h², 1, h, 1, h². Thus the original exact
budget, rather than a lumped coefficient-dependent norm constant, gives a
common bound. All polynomial identities and inequalities are kernel proofs.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

variable {n : ℕ}

def h2CutoffBudget (n : ℕ) (K Q P alpha gamma M : ℝ) : ℝ :=
  (∑ _j : Fin n, (∑ _i : Fin n, 2 * K * P * M) ^ 2 / alpha) +
    (gamma / 4) * ((Q * (Q * M)) ^ 2 + ∑ _i : Fin n, 2 * (2 * Q * P * M) ^ 2)

def h2LipschitzBudget (n : ℕ) (L Q alpha M : ℝ) : ℝ :=
  ∑ _i : Fin n, (∑ _j : Fin n, L * (Q * M)) ^ 2 / alpha

def h2MixedBudget (n : ℕ) (L Q P M : ℝ) : ℝ :=
  ∑ _i : Fin n, ∑ _j : Fin n, 2 * L * (Q * M) * P * M

theorem uniformH2Budget_decompose (K L Q P F alpha gamma M : ℝ) :
    uniformH2Budget n K L Q P F alpha gamma M =
      h2CutoffBudget n K Q P alpha gamma M + h2LipschitzBudget n L Q alpha M +
        h2MixedBudget n L Q P M + F ^ 2 / gamma := by
  unfold uniformH2Budget h2CutoffBudget h2LipschitzBudget h2MixedBudget
  ring

theorem uniformH2Budget_scaled_identity
    (h K L Q P F alpha gamma M : ℝ) (hh : h ≠ 0) (halpha : alpha ≠ 0) (hgamma : gamma ≠ 0) :
    h ^ 4 * uniformH2Budget n K (L / h) Q P (F / h ^ 2) alpha gamma (M / h) =
      h ^ 2 * h2CutoffBudget n K Q P alpha gamma M + h2LipschitzBudget n L Q alpha M +
        h * h2MixedBudget n L Q P M + F ^ 2 / gamma := by
  simp only [uniformH2Budget, h2CutoffBudget, h2LipschitzBudget, h2MixedBudget,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hh, halpha, hgamma] <;> ring

theorem uniformH2Budget_scaled_le
    (h K L Q P F alpha gamma M : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (hM : 0 ≤ M) :
    h ^ 4 * uniformH2Budget n K (L / h) Q P (F / h ^ 2) alpha gamma (M / h) ≤
      uniformH2Budget n K L Q P F alpha gamma M := by
  rw [uniformH2Budget_scaled_identity h K L Q P F alpha gamma M hh.ne' halpha.ne' hgamma.ne',
    uniformH2Budget_decompose]
  have hcut : 0 ≤ h2CutoffBudget n K Q P alpha gamma M := by unfold h2CutoffBudget; positivity
  have hmix : 0 ≤ h2MixedBudget n L Q P M := by unfold h2MixedBudget; positivity
  have hh2 : h ^ 2 ≤ 1 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
  have hc := mul_le_mul_of_nonneg_right hh2 hcut
  have hm := mul_le_mul_of_nonneg_right hh1 hmix
  nlinarith

theorem uniformH2Budget_mono_data
    (K L Q P F₀ F₁ alpha gamma M₀ M₁ : ℝ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (hF₀ : 0 ≤ F₀) (hM₀ : 0 ≤ M₀)
    (hF : F₀ ≤ F₁) (hM : M₀ ≤ M₁) :
    uniformH2Budget n K L Q P F₀ alpha gamma M₀ ≤ uniformH2Budget n K L Q P F₁ alpha gamma M₁ := by
  have hF₁ := hF₀.trans hF
  have hM₁ := hM₀.trans hM
  unfold uniformH2Budget
  gcongr

end WeightedCalderon.Friedrichs
