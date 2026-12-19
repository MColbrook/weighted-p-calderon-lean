module

public import ExplicitCaccioppoli

/-!
# Uniform Caccioppoli and H1 bounds from actual L2 data

The constants depend only on displayed common L∞ and cutoff budgets and
an ellipticity floor. They apply to every actual coefficient tuple with
those bounds. This makes the coefficient dependence of the attributed
PDEAtlas energy proof explicit, rather than assuming a uniform estimate.
Author: Codex AI; the actual energy and
restriction proofs are adapted from PDEAtlas Team, Apache-2.0, immutable
pin 5667695a5658fd715b2b0066e961f33fe056b258, Energy.lean:51–215.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

def caccioppoliBudget (n : ℕ) (K B C Q P alpha : ℝ) : ℝ :=
  1 + ((2 * (∑ _i : Fin n, ∑ _j : Fin n, K * P) + (∑ _i : Fin n, B) * Q) +
    (C + 1) * Q ^ 2) / alpha

def numericalCutoffConstant (n : ℕ) (A : Fin n → Fin n → NNReal)
    (B : Fin n → NNReal) (C Q : NNReal) (P : Fin n → NNReal) (alpha : ℝ) : ℝ :=
  1 + ((2 * (∑ i, ∑ j, (A i j : ℝ) * (P i : ℝ)) + (∑ i, (B i : ℝ)) * (Q : ℝ)) +
    ((C : ℝ) + 1) * (Q : ℝ) ^ 2) / alpha

theorem numericalCutoffConstant_le_budget
    (A : Fin n → Fin n → NNReal) (B : Fin n → NNReal) (C Q : NNReal) (P : Fin n → NNReal)
    (K Bmax Cmax Qmax Pmax alpha : ℝ) (halpha : 0 < alpha)
    (hK : 0 ≤ K) (hB : 0 ≤ Bmax) (hC : 0 ≤ Cmax) (hQ : 0 ≤ Qmax) (hP : 0 ≤ Pmax)
    (hAK : ∀ i j, (A i j : ℝ) ≤ K) (hBB : ∀ i, (B i : ℝ) ≤ Bmax)
    (hCC : (C : ℝ) ≤ Cmax) (hQQ : (Q : ℝ) ≤ Qmax) (hPP : ∀ i, (P i : ℝ) ≤ Pmax) :
    numericalCutoffConstant n A B C Q P alpha ≤ caccioppoliBudget n K Bmax Cmax Qmax Pmax alpha := by
  unfold numericalCutoffConstant caccioppoliBudget
  gcongr <;> first | exact hAK _ _ | exact hBB _ | exact hCC | exact hQQ | exact hPP _

theorem cutoffGradientConstant_le_budget
    (a : Fin n → Fin n → DerivLp n ∞ Ω) (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (K B C Q P alpha : ℝ) (halpha : 0 < alpha)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖a i j‖ ≤ K) (hBB : ∀ i, ‖b i‖ ≤ B) (hCC : ‖c‖ ≤ C)
    (hQQ : ‖testFunctionLpTop (n := n) (Ω := Ω) η‖ ≤ Q)
    (hPP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖ ≤ P) :
    cutoffGradientConstant a b c η alpha ≤ caccioppoliBudget n K B C Q P alpha :=
  numericalCutoffConstant_le_budget (fun i j ↦ ‖a i j‖₊) (fun i ↦ ‖b i‖₊) ‖c‖₊
    ‖testFunctionLpTop (n := n) (Ω := Ω) η‖₊
    (fun i ↦ ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖₊)
    K B C Q P alpha halpha hK hB hC hQ hP hAK hBB hCC hQQ hPP

theorem caccioppoliBudget_pos (K B C Q P alpha : ℝ) (halpha : 0 < alpha)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hP : 0 ≤ P) :
    0 < caccioppoliBudget n K B C Q P alpha := by
  unfold caccioppoliBudget
  positivity

theorem uniform_cutoff_gradient_estimate
    (hΩ : IsOpen Ω) (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω) {alpha : ℝ} (ha : AEUniformlyElliptic a alpha)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hη : tsupport η.toFun ⊆ Ω)
    (K B C Q P : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖a i j‖ ≤ K) (hBB : ∀ i, ‖b i‖ ≤ B) (hCC : ‖c‖ ≤ C)
    (hQQ : ‖testFunctionLpTop (n := n) (Ω := Ω) η‖ ≤ Q)
    (hPP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖ ≤ P) :
    ∀ (f : DerivLp n 2 Ω) (u : H¹(Ω)), IsInteriorWeakFullDivergenceSolution a b c f u →
      ∀ i : Fin n, ‖testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) u‖ ≤
        caccioppoliBudget n K B C Q P alpha * (‖f‖ + ‖wkpBaseCoordinateCLM u‖) := by
  intro f u hu i
  exact (explicit_cutoff_gradient_estimate hΩ a b c ha η hη f u hu i).trans
    (mul_le_mul_of_nonneg_right
      (cutoffGradientConstant_le_budget a b c η K B C Q P alpha ha.1 hK hB hC hQ hP hAK hBB hCC hQQ hPP)
      (by positivity))

theorem uniform_interior_h1_estimate
    (hΩ : IsOpen Ω) (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω) {alpha : ℝ} (ha : AEUniformlyElliptic a alpha)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hη : tsupport η.toFun ⊆ Ω)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (hηone : ∀ x ∈ V, η.toFun x = 1)
    (K B C Q P : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖a i j‖ ≤ K) (hBB : ∀ i, ‖b i‖ ≤ B) (hCC : ‖c‖ ≤ C)
    (hQQ : ‖testFunctionLpTop (n := n) (Ω := Ω) η‖ ≤ Q)
    (hPP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖ ≤ P)
    (f : DerivLp n 2 Ω) (u : H¹(Ω)) (hu : IsInteriorWeakFullDivergenceSolution a b c f u) :
    ‖restrictCLM hV hsub u‖ ≤
      (1 + n * caccioppoliBudget n K B C Q P alpha) * (‖f‖ + ‖wkpBaseCoordinateCLM u‖) := by
  let C₁ := caccioppoliBudget n K B C Q P alpha
  have hbound := uniform_cutoff_gradient_estimate hΩ a b c ha η hη K B C Q P hK hB hC hQ hP hAK hBB hCC hQQ hPP
  let R : ℝ := ‖f‖ + ‖wkpBaseCoordinateCLM u‖
  have heq (i : Fin n) :
      restrictDerivLp hsub
          (testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) u) =
        restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n i) u) := by
    apply Lp.ext
    filter_upwards [restrictDerivLp_apply_ae hsub
      (testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) u),
      restrictDerivLp_apply_ae hsub (wkpCoordinateCLM (singleDerivIndex n i) u),
      ae_mono (domainMeasure_le hsub) (Lp.coeFn_lpSMul
        (r := (2 : ℝ≥0∞)) (testFunctionLpTop (Ω := Ω) η)
        (wkpCoordinateCLM (singleDerivIndex n i) u)),
      ae_mono (domainMeasure_le hsub) (testFunctionLpTop_apply_ae (Ω := Ω) η),
      ae_restrict_mem hV] with x hx hy hz hq hxV
    rw [hx, hy, hz, Pi.smul_apply', hq, hηone x hxV, one_smul]
  have hderiv (i : Fin n) :
      ‖restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n i) u)‖ ≤ C₁ * R :=
    heq i ▸ (norm_restrictDerivLp_le hsub _).trans (hbound f u hu i)
  have hbase : ‖restrictDerivLp hsub (wkpBaseCoordinateCLM u)‖ ≤ R :=
    (norm_restrictDerivLp_le hsub _).trans (le_add_of_nonneg_left (norm_nonneg f))
  calc
    _ ≤ ‖restrictDerivLp hsub (wkpBaseCoordinateCLM u)‖ +
        ∑ i, ‖restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n i) u)‖ := by
      change ‖(restrictCLM hV hsub u : WkpAmbientOn n 1 2 V)‖ ≤ _
      rw [restrictCLM_apply_coe]
      have hn := ambient_norm_le_base_add_sum_deriv
        (restrictCLM hV hsub u : WkpAmbientOn n 1 2 V)
      simpa only [restrictCLM_apply_coe, restrictAmbient_apply,
        wkpBaseCoordinateCLM_apply, wkpCoordinateCLM_apply] using hn
    _ ≤ R + ∑ _i : Fin n, C₁ * R :=
      add_le_add hbase (Finset.sum_le_sum fun i _ ↦ hderiv i)
    _ = (1 + n * C₁) * R := by simp; ring


end WeightedCalderon.Friedrichs
