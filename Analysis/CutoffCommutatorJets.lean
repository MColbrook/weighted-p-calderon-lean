module

public import CutoffCommutator
public import LInfinityProductJets

/-!
# Actual cutoff-commutator jets with uniform semiclassical caps

Every row is the true classical Leibniz derivative represented in L-infinity.
For h≤1 the fixed cutoff derivatives have a concrete cap, and the extra
h in the zeroth principal term costs nothing. Hence the h-factored
commutator is a genuine first-order family with h-uniform jet budgets.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev Distributions

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

def compactDerivativeJets (ψ : NativeTest n) (σ β : List (Fin n)) : DerivLp n ∞ univ :=
  testJetTop (asGlobalTest ψ) (β ++ σ)

theorem compactDerivativeJets_ae (ψ : NativeTest n) (σ β : List (Fin n)) :
    (compactDerivativeJets ψ σ β : Space n → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (PDE.iteratedPartialDeriv σ ψ.toFun) := by
  rw [iteratedPartialDeriv_append_left]
  exact testJetTop_ae (asGlobalTest ψ) (β ++ σ)

def cutoffCommutatorJets (h : ℝ)
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (ψ : NativeTest n) : CutoffCommutatorIndex n → List (Fin n) → DerivLp n ∞ univ
  | .inl (i,j), β => h • topProductJets (J (.inr (.inr (i,j)))) (compactDerivativeJets ψ [i,j]) β
  | .inr (.inl (i,j)), β => topProductJets (J (.inr (.inr (i,j)))) (compactDerivativeJets ψ [i]) β
  | .inr (.inr (.inl (i,j))), β => topProductJets (J (.inr (.inr (i,j)))) (compactDerivativeJets ψ [j]) β
  | .inr (.inr (.inr j)), β => topProductJets (J (.inr (.inl j))) (compactDerivativeJets ψ [j]) β

theorem cutoffCommutatorJets_ae (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β (F t))
    (ψ : NativeTest n) (t : CutoffCommutatorIndex n) (β : List (Fin n)) :
    (cutoffCommutatorJets h J ψ t β : Space n → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (cutoffCommutatorCoefficient h F ψ.toFun t) := by
  have hp (s : FullLinearCoefficientIndex n) (σ : List (Fin n)) :=
    topProductJets_ae (F s) (PDE.iteratedPartialDeriv σ ψ.toFun) (hF s)
      (PDE.contDiff_top_iteratedPartialDeriv ψ.contDiff σ)
      (J s) (compactDerivativeJets ψ σ) (hJ s) (compactDerivativeJets_ae ψ σ) β
  rcases t with ⟨i,j⟩ | (⟨i,j⟩ | (⟨i,j⟩ | j))
  · change ((h • topProductJets (J (.inr (.inr (i,j)))) (compactDerivativeJets ψ [i,j]) β : DerivLp n ∞ univ) : Space n → ℝ)
        =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β
          (fun x => h * F (.inr (.inr (i,j))) x * PDE.iteratedPartialDeriv [i,j] ψ.toFun x)
    have heq : (fun x => h * F (.inr (.inr (i,j))) x * PDE.iteratedPartialDeriv [i,j] ψ.toFun x) =
        h • (fun x => F (.inr (.inr (i,j))) x * PDE.iteratedPartialDeriv [i,j] ψ.toFun x) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq]
    filter_upwards [Lp.coeFn_smul h (topProductJets (J (.inr (.inr (i,j)))) (compactDerivativeJets ψ [i,j]) β),
      hp (.inr (.inr (i,j))) [i,j]] with x hs hx
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx]
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (congrFun (PDE.iteratedPartialDeriv_const_smul h β
        (fun x => F (.inr (.inr (i,j))) x * PDE.iteratedPartialDeriv [i,j] ψ.toFun x)) x).symm
  · exact hp (.inr (.inr (i,j))) [i]
  · exact hp (.inr (.inr (i,j))) [j]
  · exact hp (.inr (.inl j)) [j]

set_option maxHeartbeats 1500000 in
theorem cutoffCommutatorJets_scaled_norm (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (ψ : NativeTest n) (r : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hJ : ∀ t β, β.length ≤ r → h ^ β.length * ‖J t β‖ ≤ D)
    (t : CutoffCommutatorIndex n) (β : List (Fin n)) (hβ : β.length ≤ r) :
    h ^ β.length * ‖cutoffCommutatorJets h J ψ t β‖ ≤
      (2 : ℝ) ^ r * D * compactTopJetSum ψ (r + 2) := by
  have hp (s : FullLinearCoefficientIndex n) (σ : List (Fin n)) (hσ : σ.length ≤ 2) :
      h ^ β.length * ‖topProductJets (J s) (compactDerivativeJets ψ σ) β‖ ≤
        (2 : ℝ) ^ r * D * compactTopJetSum ψ (r + 2) := by
    have hb := topProductJets_scaled_norm h hh (J s) (compactDerivativeJets ψ σ) β
      D (compactTopJetSum ψ (r + 2)) hD
      (fun δ hδ => hJ s δ (hδ.trans hβ))
      (fun δ hδ => testJetTop_append_scaled_norm_le h hh hh1 ψ r δ σ (hδ.trans hβ) hσ)
    refine hb.trans ?_
    have hpow : (2 : ℝ) ^ β.length ≤ (2 : ℝ) ^ r := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hβ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hD)
      (compactTopJetSum_nonneg ψ (r + 2))
  rcases t with ⟨i,j⟩ | (⟨i,j⟩ | (⟨i,j⟩ | j))
  · change h ^ β.length * ‖h • topProductJets (J (.inr (.inr (i,j)))) (compactDerivativeJets ψ [i,j]) β‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    calc
      _ = h * (h ^ β.length * ‖topProductJets (J (.inr (.inr (i,j)))) (compactDerivativeJets ψ [i,j]) β‖) := by ring
      _ ≤ 1 * (h ^ β.length * ‖topProductJets (J (.inr (.inr (i,j)))) (compactDerivativeJets ψ [i,j]) β‖) :=
        mul_le_mul_of_nonneg_right hh1 (mul_nonneg (pow_nonneg hh _) (norm_nonneg _))
      _ ≤ _ := by simpa only [one_mul] using hp (.inr (.inr (i,j))) [i,j] (by simp)
  · exact hp (.inr (.inr (i,j))) [i] (by simp)
  · exact hp (.inr (.inr (i,j))) [j] (by simp)
  · exact hp (.inr (.inl j)) [j] (by simp)


end WeightedCalderon.Friedrichs
