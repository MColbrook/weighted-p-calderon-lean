module

public import NativeEllipticSobolev
public import NativeCutoffDataEquation
public import NativeLocalizedStep

/-!
# Concrete elliptic localization induction step for the actual source operator

The true local weak equation determines the forcing, and the actual
cutoff commutator and all-order elliptic estimates are instantiated.
Only the previous-order induction bound and the original base L2 bound
remain displayed inputs. No same-order inverse estimate is assumed.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
Cutoff commutator and fixed-cutoff jet bounds: Codex AI.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open WeightedCalderon.Profile

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def cutoffForcingScaledConstant (n k : ℕ) (ψ : NativeTest n) : ℝ :=
  (Fintype.card (DerivIndex n k) : ℝ) * (2 : ℝ) ^ k * compactTopJetSum ψ k

def cutoffCommutatorScaledConstant (n k : ℕ) (ψ : NativeTest n) (D : ℝ) : ℝ :=
  (Fintype.card (DerivIndex n k) : ℝ) * (2 : ℝ) ^ k *
    ((Fintype.card (CutoffCommutatorIndex n) : ℝ) * ((2 : ℝ) ^ k * D * compactTopJetSum ψ (k + 2)))

def localizedInverseStepConstant (n k : ℕ) (ψ : NativeTest n) (Ck Dcap Dprev Ebase : ℝ) : ℝ :=
  Ck * (cutoffForcingScaledConstant n k ψ + cutoffCommutatorScaledConstant n k ψ Dcap * Dprev +
    ‖testJetTop (asGlobalTest ψ) []‖ * Ebase)

theorem native_elliptic_localized_inverse_step
    (hΩ : IsOpen Ω) (hN : IsOpen N) (hNΩ : N ⊆ Ω)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (A : Fin n → Fin n → W^{1,∞}(ℝ^n))
    (Lip : Fin n → Fin n → NNReal)
    (ha : ∀ i j, LipschitzWith (Lip i j) (F (.inr (.inr (i,j)))))
    (hrep : ∀ i j, (wkpBaseCoordinateCLM (A i j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      F (.inr (.inr (i,j))))
    {alpha : ℝ} (halpha : 0 < alpha)
    (hEll : AEUniformlyElliptic (fun i j ↦ wkpBaseCoordinateCLM (A i j)) alpha)
    (χ : NativeTest n) (hχΩ : tsupport χ.toFun ⊆ Ω) (hχone : ∀ x ∈ N, χ.toFun x = 1)
    (ρ : NativeTest n) (hρN : tsupport ρ.toFun ⊆ N)
    (η : NativeTest n) (hηN : tsupport η.toFun ⊆ N)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : IsOpen V) (hVN : V ⊆ N)
    (hρone : ∀ x ∈ V, ρ.toFun x = 1) (hηone : ∀ x ∈ V, η.toFun x = 1)
    (K L B C Q₁ P₁ Q₂ P₂ D : ℝ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hQ₁ : 0 ≤ Q₁) (hP₁ : 0 ≤ P₁) (hQ₂ : 0 ≤ Q₂) (hP₂ : 0 ≤ P₂) (hD : 0 ≤ D)
    (hAK : ∀ i j, ‖wkpBaseCoordinateCLM (A i j)‖ ≤ K)
    (hLip : ∀ i j, (Lip i j : ℝ) ≤ L / h) (hAD : ∀ i j, ‖A i j‖ ≤ D / h)
    (hb : ∀ j, ‖nativeDivergenceDrift (Ω := Ω) h
      (fun i j ↦ J (.inr (.inr (i,j)))) (fun j ↦ J (.inr (.inl j))) j‖ ≤ h * B)
    (hc : ‖restrictDerivLp (subset_univ Ω) (J (.inl ()) [])‖ ≤ C)
    (hχQ : ‖testFunctionLpTop (n := n) (Ω := Ω) χ‖ ≤ Q₁)
    (hdχP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) χ i‖ ≤ P₁)
    (hηQ : ‖testFunctionLpTop (n := n) (Ω := univ) η‖ ≤ Q₂)
    (hdηP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖ ≤ P₂)
    (Kjet : ℕ → FullLinearCoefficientIndex n → ℝ) (hKjet : ∀ r t, 0 ≤ Kjet r t)
    (hjets : ∀ r t β, β.length ≤ r → h ^ β.length * ‖J t β‖ ≤ Kjet r t)
    (μ : Approximation.Mollifier n) (k : ℕ)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ V)
    (G : WkpSpaceOn n k 2 univ) (u : H¹(N))
    (hu : IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ restrictDerivLp (subset_univ N)
        (h ^ 2 • restrictDerivLp (subset_univ univ) (J (.inr (.inr (i,j))) [])))
      (fun j ↦ restrictDerivLp (subset_univ N) (nativeDivergenceDrift (Ω := univ) h
        (fun i j ↦ J (.inr (.inr (i,j)))) (fun j ↦ J (.inr (.inl j))) j))
      (restrictDerivLp (subset_univ N) (-restrictDerivLp (subset_univ univ) (J (.inl ()) [])))
      (-restrictDerivLp (subset_univ N) (wkpBaseCoordinateCLM G)) u)
    (U : WkpSpaceOn n (k + 2) 2 univ)
    (hbase : baseRepresentative U =ᵐ[domainMeasure n N] baseRepresentative u)
    (Dcap Dprev Ebase : ℝ) (hDcap : 0 ≤ Dcap) (hDprev : 0 ≤ Dprev)
    (hcap : ∀ t β, β.length ≤ k → h ^ β.length * ‖J t β‖ ≤ Dcap)
    (hprev : scaledGraphSum h (lowerOrderCLM (by omega : k + 1 ≤ k + 2) U) ≤
      Dprev / h * scaledGraphSum h G)
    (hL2 : ‖wkpBaseCoordinateCLM U‖ ≤ Ebase / h * scaledGraphSum h G) :
    scaledGraphSum h (nativeCompactMultiplier (k + 2) ψ U) ≤
      localizedInverseStepConstant n k ψ
        (compactTestEstimateConstant n
          |scaledInteriorFullNormConstant hN ρ hρN K L B C Q₁ P₁ Q₂ P₂ D alpha| Kjet k)
        Dcap Dprev Ebase / h * scaledGraphSum h G := by
  let P := nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length
  let Q := nativeCompactMultiplier k ψ
  let R := nativeSobolevCutoffCommutator h k F hF J hJ ψ
  let W := nativeCompactMultiplier (k + 2) ψ U
  let Z := lowerOrderCLM (by omega : k + 1 ≤ k + 2) U
  let Ck := compactTestEstimateConstant n
    |scaledInteriorFullNormConstant hN ρ hρN K L B C Q₁ P₁ Q₂ P₂ D alpha| Kjet k
  have hCk : 0 ≤ Ck := compactTestEstimateConstant_nonneg _ (abs_nonneg _) Kjet hKjet k
  have hQ : scaledGraphSum h (Q G) ≤ cutoffForcingScaledConstant n k ψ * scaledGraphSum h G :=
    nativeCompactMultiplier_scaled_norm μ h hh.le hh1 k ψ G
  have hR : scaledGraphSum h (R Z) ≤ cutoffCommutatorScaledConstant n k ψ Dcap * scaledGraphSum h Z :=
    nativeSobolevCutoffCommutator_scaled_norm μ h hh.le hh1 k F hF J hJ ψ Dcap hDcap hcap Z
  have hQc : 0 ≤ cutoffForcingScaledConstant n k ψ := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (compactTopJetSum_nonneg _ _)
  have hRc : 0 ≤ cutoffCommutatorScaledConstant n k ψ Dcap := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hDcap)
        (compactTopJetSum_nonneg _ _)))
  have hEq : P W = Q G + h • R Z :=
    native_cutoff_original_data_equation μ h k hN F hF J hJ G u hu U hbase ψ (hψ.trans hVN)
  have hEst : scaledGraphSum h W ≤ Ck * (scaledGraphSum h (P W) + ‖wkpBaseCoordinateCLM W‖) := by
    have he := native_elliptic_sobolev_cutoff_all_orders hΩ hN hNΩ h hh hh1 F hF J hJ A Lip ha hrep halpha hEll
      χ hχΩ hχone ρ hρN η hηN V hV hVN hρone hηone K L B C Q₁ P₁ Q₂ P₂ D
      hK hL hB hC hQ₁ hP₁ hQ₂ hP₂ hD hAK hLip hAD hb hc hχQ hdχP hηQ hdηP
      Kjet hKjet hjets μ k ψ hψ U
    rw [← nativeCompactMultiplier_eq_higherOrderCutoff μ (k + 2) (by omega) ψ] at he
    exact he
  have hWbase : ‖wkpBaseCoordinateCLM W‖ ≤
      (‖testJetTop (asGlobalTest ψ) []‖ * Ebase) / h * scaledGraphSum h G := by
    have hb0 : ‖wkpBaseCoordinateCLM W‖ ≤
        ‖testJetTop (asGlobalTest ψ) []‖ * ‖wkpBaseCoordinateCLM U‖ := by
      dsimp only [W, nativeCompactMultiplier]
      rw [nativeSobolevMultiplier_base, nativeCoefficientGraph_base]
      exact Lp.norm_smul_le _ _
    exact hb0.trans ((mul_le_mul_of_nonneg_left hL2 (norm_nonneg _)).trans_eq (by ring))
  exact localized_scaled_inverse_step h hh hh1 P Q R W Z G hEq Ck
    (cutoffForcingScaledConstant n k ψ) (cutoffCommutatorScaledConstant n k ψ Dcap)
    Dprev (‖testJetTop (asGlobalTest ψ) []‖ * Ebase) hCk hQc hRc hDprev hEst hQ hR hprev hWbase

end WeightedCalderon.Friedrichs
