module

public import CutoffCommutatorJets
public import NativeSobolevFiniteOperator
public import NativeSobolevDensity
public import NativeFiniteScaledNorm

/-!
# The actual first-order cutoff commutator on whole Sobolev graphs

Genuine smooth density extends the compact-test identity to every whole
H^{k+2} state. The h-factored operator acts on H^{k+1}, and its scaled norm
is controlled by actual coefficient-jet caps and the fixed cutoff norm sum.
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

def nativeCompactMultiplier (k : ℕ) (ψ : NativeTest n) :
    WkpSpaceOn n k 2 univ →L[ℝ] WkpSpaceOn n k 2 univ :=
  nativeSobolevMultiplier k (nativeCoefficientGraph k ψ.toFun ψ.contDiff
    (testJetTop (asGlobalTest ψ)) (testJetTop_ae (asGlobalTest ψ)))

theorem nativeCompactMultiplier_on_test (k : ℕ) (ψ φ : NativeTest n) :
    nativeCompactMultiplier k ψ
      (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ) =
        globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ)
          (coefficientMultiplierLinear ψ.toFun ψ.contDiff φ) := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  rw [nativeCompactMultiplier, nativeSobolevMultiplier_base, nativeCoefficientGraph_base,
    nativeCanonicalGraph_base, nativeCanonicalGraph_base,
    nativeTestJetLinear_eq, nativeTestJetLinear_eq]
  apply Lp.ext
  filter_upwards [testJetTop_ae (asGlobalTest ψ) [], testJetLp_ae (asGlobalTest φ) [],
    testJetLp_ae (asGlobalTest (coefficientMultiplierLinear ψ.toFun ψ.contDiff φ)) [],
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testJetTop (asGlobalTest ψ) []) (testJetLp (asGlobalTest φ) [])]
      with x hψ hφ hp hm
  rw [hm]
  simp only [Pi.smul_apply', smul_eq_mul, hψ, hφ, hp, PDE.iteratedPartialDeriv]
  rfl

theorem lowerOrder_nativeCanonical {m k : ℕ} (hkm : k ≤ m) (φ : NativeTest n) :
    lowerOrderCLM (n := n) (p := (2 : ENNReal)) (Ω := univ) hkm
      (globalTestFunctionToWkpOn (n := n) (k := m) (p := (2 : ENNReal)) (Ω := univ) φ) =
        globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  rw [wkpBaseCoordinateCLM_lowerOrderCLM, nativeCanonicalGraph_base, nativeCanonicalGraph_base]

def nativeSobolevCutoffCommutator (h : ℝ) (k : ℕ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β (F t))
    (ψ : NativeTest n) : WkpSpaceOn n (k + 1) 2 univ →L[ℝ] WkpSpaceOn n k 2 univ :=
  nativeSobolevFiniteOperator h (k + 1) k (cutoffCommutatorCoefficient h F ψ.toFun)
    (cutoffCommutatorCoefficient_contDiff h F hF ψ.toFun ψ.contDiff)
    (cutoffCommutatorJets h J ψ) (cutoffCommutatorJets_ae h F hF J hJ ψ)
    cutoffCommutatorWord (fun t => by have ht := cutoffCommutatorWord_length t; omega)

set_option maxHeartbeats 1500000 in
theorem nativeSobolev_cutoff_commutator (μ : Approximation.Mollifier n) (h : ℝ) (k : ℕ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β (F t))
    (ψ : NativeTest n) (U : WkpSpaceOn n (k + 2) 2 univ) :
    nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length
        (nativeCompactMultiplier (k + 2) ψ U) -
      nativeCompactMultiplier k ψ
        (nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length U) =
      h • nativeSobolevCutoffCommutator h k F hF J hJ ψ
        (lowerOrderCLM (by omega : k + 1 ≤ k + 2) U) := by
  let P := nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length
  let L := P.comp (nativeCompactMultiplier (k + 2) ψ) - (nativeCompactMultiplier k ψ).comp P
  let R := h • (nativeSobolevCutoffCommutator h k F hF J hJ ψ).comp
    (lowerOrderCLM (n := n) (p := (2 : ENNReal)) (Ω := univ) (by omega : k + 1 ≤ k + 2))
  apply congrFun ((denseRange_nativeCanonicalGraph μ (k + 2)).equalizer L.continuous R.continuous ?_) U
  funext φ
  change P (nativeCompactMultiplier (k + 2) ψ _) - nativeCompactMultiplier k ψ (P _) = _
  dsimp only [P]
  rw [nativeCompactMultiplier_on_test, nativeSobolevWordOperator_on_test,
    nativeSobolevWordOperator_on_test, nativeCompactMultiplier_on_test]
  change _ = h • nativeSobolevCutoffCommutator h k F hF J hJ ψ
    (lowerOrderCLM (by omega : k + 1 ≤ k + 2)
      (globalTestFunctionToWkpOn (n := n) (k := k + 2) (p := (2 : ENNReal)) (Ω := univ) φ))
  rw [lowerOrder_nativeCanonical]
  unfold nativeSobolevCutoffCommutator
  rw [nativeSobolevFiniteOperator_on_test]
  have heq := congrArg (globalTestFunctionToWkpOnLinear (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ))
    (nativeFull_cutoff_commutator h F hF ψ.toFun ψ.contDiff φ)
  simpa only [map_sub, map_smul, globalTestFunctionToWkpOnLinear] using! heq

set_option maxHeartbeats 1500000 in
theorem nativeSobolevCutoffCommutator_scaled_norm (μ : Approximation.Mollifier n)
    (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (k : ℕ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β (F t))
    (ψ : NativeTest n) (D : ℝ) (hD : 0 ≤ D)
    (hcap : ∀ t β, β.length ≤ k → h ^ β.length * ‖J t β‖ ≤ D)
    (U : WkpSpaceOn n (k + 1) 2 univ) :
    scaledGraphSum h (nativeSobolevCutoffCommutator h k F hF J hJ ψ U) ≤
      (Fintype.card (DerivIndex n k) : ℝ) * (2 : ℝ) ^ k *
        ((Fintype.card (CutoffCommutatorIndex n) : ℝ) *
          ((2 : ℝ) ^ k * D * compactTopJetSum ψ (k + 2))) * scaledGraphSum h U := by
  have hn := native_finite_operator_scaled_norm μ h hh k 1
    (cutoffCommutatorCoefficient h F ψ.toFun)
    (cutoffCommutatorCoefficient_contDiff h F hF ψ.toFun ψ.contDiff)
    (cutoffCommutatorJets h J ψ) (cutoffCommutatorJets_ae h F hF J hJ ψ)
    cutoffCommutatorWord cutoffCommutatorWord_length
    (fun _ => (2 : ℝ) ^ k * D * compactTopJetSum ψ (k + 2))
    (fun _ => mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hD) (compactTopJetSum_nonneg _ _))
    (fun t β hβ => cutoffCommutatorJets_scaled_norm h hh hh1 J ψ k D hD hcap t β hβ) U
  simpa only [nativeSobolevCutoffCommutator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hn

theorem scaledGraphSum_smul_real {k : ℕ} (h r : ℝ) (U : WkpSpaceOn n k 2 univ) :
    scaledGraphSum h (r • U) = |r| * scaledGraphSum h U := by
  change (∑ d : DerivIndex n k, h ^ d.toList.length * ‖r • (U : WkpAmbientOn n k 2 univ) d‖) = _
  simp only [norm_smul, Real.norm_eq_abs, scaledGraphSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

set_option maxHeartbeats 1500000 in
theorem nativeSobolev_cutoff_commutator_scaled_bound (μ : Approximation.Mollifier n)
    (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (k : ℕ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β (F t))
    (ψ : NativeTest n) (D : ℝ) (hD : 0 ≤ D)
    (hcap : ∀ t β, β.length ≤ k → h ^ β.length * ‖J t β‖ ≤ D)
    (U : WkpSpaceOn n (k + 2) 2 univ) :
    scaledGraphSum h
      (nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length
          (nativeCompactMultiplier (k + 2) ψ U) -
        nativeCompactMultiplier k ψ
          (nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length U)) ≤
      h * ((Fintype.card (DerivIndex n k) : ℝ) * (2 : ℝ) ^ k *
        ((Fintype.card (CutoffCommutatorIndex n) : ℝ) *
          ((2 : ℝ) ^ k * D * compactTopJetSum ψ (k + 2)))) *
        scaledGraphSum h (lowerOrderCLM (by omega : k + 1 ≤ k + 2) U) := by
  rw [nativeSobolev_cutoff_commutator μ h k F hF J hJ ψ U,
    scaledGraphSum_smul_real, abs_of_nonneg hh]
  have hb := nativeSobolevCutoffCommutator_scaled_norm μ h hh hh1 k F hF J hJ ψ D hD hcap
    (lowerOrderCLM (by omega : k + 1 ≤ k + 2) U)
  exact (mul_le_mul_of_nonneg_left hb hh).trans_eq (by ring)

end WeightedCalderon.Friedrichs
