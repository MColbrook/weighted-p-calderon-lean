module

public import CutoffGradientEnergy
public import UniformCaccioppoli

/-!
# Actual h-scaled Caccioppoli gradient estimate

The principal/drift coefficients have actual L∞ bounds h²K/hB and the
actual ellipticity floor is h²κ. The proved quadratic energy inequality
bounds h times the cutoff gradient using a constant independent of h.
Every state and weak equation is the actual Sobolev/integral object.
Author: Codex AI. The underlying energy proof
is attributed in CutoffGradientEnergy to PDEAtlas Team, Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

def mixedBudget (n : ℕ) (K B Q P : ℝ) : ℝ :=
  2 * (∑ _i : Fin n, ∑ _j : Fin n, K * P) + (∑ _i : Fin n, B) * Q

def dataBudget (C Q : ℝ) : ℝ := (C + 1) * Q ^ 2

theorem numeric_mixed_le (A : Fin n → Fin n → NNReal) (B : Fin n → NNReal)
    (Q : NNReal) (P : Fin n → NNReal) (K Bmax Qmax Pmax : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ Bmax) (hQ : 0 ≤ Qmax) (hP : 0 ≤ Pmax)
    (hAK : ∀ i j, (A i j : ℝ) ≤ K) (hBB : ∀ i, (B i : ℝ) ≤ Bmax)
    (hQQ : (Q : ℝ) ≤ Qmax) (hPP : ∀ i, (P i : ℝ) ≤ Pmax) :
    2 * (∑ i, ∑ j, (A i j : ℝ) * (P i : ℝ)) + (∑ i, (B i : ℝ)) * (Q : ℝ) ≤
      mixedBudget n K Bmax Qmax Pmax := by
  unfold mixedBudget
  gcongr <;> first | exact hAK _ _ | exact hPP _ | exact hBB _

theorem cutoffMixedConstant_le_caps
    (a : Fin n → Fin n → DerivLp n ∞ Ω) (b : Fin n → DerivLp n ∞ Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (K B Q P : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖a i j‖ ≤ K) (hBB : ∀ i, ‖b i‖ ≤ B)
    (hQQ : ‖testFunctionLpTop (n := n) (Ω := Ω) η‖ ≤ Q)
    (hPP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖ ≤ P) :
    cutoffMixedConstant a b η ≤ mixedBudget n K B Q P :=
  numeric_mixed_le (fun i j ↦ ‖a i j‖₊) (fun i ↦ ‖b i‖₊)
    ‖testFunctionLpTop (n := n) (Ω := Ω) η‖₊
    (fun i ↦ ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖₊)
    K B Q P hK hB hQ hP hAK hBB hQQ hPP

theorem mixedBudget_scaled_le (h K B Q P : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hP : 0 ≤ P) :
    mixedBudget n (h ^ 2 * K) (h * B) Q P ≤ h * mixedBudget n K B Q P := by
  let A := 2 * (∑ _i : Fin n, ∑ _j : Fin n, K * P)
  let D := (∑ _i : Fin n, B) * Q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hleft : mixedBudget n (h ^ 2 * K) (h * B) Q P = h ^ 2 * A + h * D := by
    simp only [mixedBudget, A, D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hright : h * mixedBudget n K B Q P = h * (A + D) := rfl
  rw [hleft, hright]
  have hh2 : h ^ 2 ≤ h := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
  nlinarith [mul_le_mul_of_nonneg_right hh2 hA]

theorem quadratic_energy_bound {κ M D X R : ℝ}
    (hκ : 0 < κ) (hM : 0 ≤ M) (hD : 0 ≤ D) (hX : 0 ≤ X) (hR : 0 ≤ R)
    (he : κ * X ^ 2 ≤ M * X * R + D * R ^ 2) :
    X ≤ (1 + (M + D) / κ) * R := by
  let C := 1 + (M + D) / κ
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hCa : κ * C = κ + M + D := by dsimp [C]; field_simp [hκ.ne'] <;> ring
  by_contra! h
  have hRX : R < X := (le_mul_of_one_le_left hR hC).trans_lt h
  have hXp : 0 < X := hR.trans_lt hRX
  have hmul := mul_lt_mul_of_pos_left h (mul_pos hκ hXp)
  have hDR : D * R ^ 2 ≤ D * X * R := by nlinarith [mul_nonneg hD hR]
  nlinarith [hCa, mul_pos hκ (mul_pos hXp hXp)]

theorem scaled_cutoff_gradient_estimate
    (hΩ : IsOpen Ω) (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (a : Fin n → Fin n → DerivLp n ∞ Ω) (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (κ : ℝ) (hκ : 0 < κ) (ha : AEUniformlyElliptic a (h ^ 2 * κ))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hη : tsupport η.toFun ⊆ Ω)
    (K B C Q P : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖a i j‖ ≤ h ^ 2 * K) (hBB : ∀ i, ‖b i‖ ≤ h * B) (hCC : ‖c‖ ≤ C)
    (hQQ : ‖testFunctionLpTop (n := n) (Ω := Ω) η‖ ≤ Q)
    (hPP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖ ≤ P) :
    ∀ (f : DerivLp n 2 Ω) (u : H¹(Ω)), IsInteriorWeakFullDivergenceSolution a b c f u →
      ∀ i : Fin n, h * ‖testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) u‖ ≤
        caccioppoliBudget n K B C Q P κ * (‖f‖ + ‖wkpBaseCoordinateCLM u‖) := by
  intro f u hu i
  let G := cutoffGradientNorm η u
  let R := ‖f‖ + ‖wkpBaseCoordinateCLM u‖
  have hG : 0 ≤ G := norm_nonneg _
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hMixed : cutoffMixedConstant a b η ≤ h * mixedBudget n K B Q P :=
    (cutoffMixedConstant_le_caps a b η (h ^ 2 * K) (h * B) Q P
      (mul_nonneg (sq_nonneg h) hK) (mul_nonneg hh.le hB) hQ hP hAK hBB hQQ hPP).trans
        (mixedBudget_scaled_le h K B Q P hh hh1 hK hB hQ hP)
  have hData : cutoffDataConstant c η ≤ dataBudget C Q := by
    dsimp only [cutoffDataConstant, dataBudget]
    gcongr
  have hM0 : 0 ≤ mixedBudget n K B Q P := by unfold mixedBudget; positivity
  have hD0 : 0 ≤ dataBudget C Q := by unfold dataBudget; positivity
  have he := cutoff_gradient_energy hΩ a b c ha η hη f u hu
  have he' : (h ^ 2 * κ) * G ^ 2 ≤ (h * mixedBudget n K B Q P) * G * R + dataBudget C Q * R ^ 2 :=
    he.trans (by change _ ≤ (h * mixedBudget n K B Q P) * G * R + dataBudget C Q * R ^ 2; gcongr)
  have hnorm : κ * (h * G) ^ 2 ≤ mixedBudget n K B Q P * (h * G) * R + dataBudget C Q * R ^ 2 := by
    nlinarith only [he']
  have hb := quadratic_energy_bound hκ hM0 hD0 (mul_nonneg hh.le hG) hR hnorm
  exact (mul_le_mul_of_nonneg_left (cutoffGradient_coordinate_le η u i) hh.le).trans hb

end WeightedCalderon.Friedrichs
