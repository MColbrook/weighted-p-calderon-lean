module

public import NativeAdjointPairing
public import ScaledEllipticity

/-!
# Actual native-adjoint L2 solutions acquire genuine compact H1 graphs

The full tested equation is converted to the proved restricted-measure
Friedrichs integral equation, with explicit true first/second coefficient
jets. The existing matrix commutator/coercivity/recovery proof constructs
H1; no derivative, mollified derivative bound, or H1 certificate for the
original L2 unknown is assumed.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile
open SobolevSpace.Extension.Lp

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem inner_adjointTest_scaledGraph
    (h : ℝ) (A : Fin n → Fin n → Coefficient n)
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hA0 : ∀ i j, coefficientBase (A i j) = J (.inr (.inr (i,j))) [])
    (hA1 : ∀ i j, coefficientDerivative (A i j) j = J (.inr (.inr (i,j))) [j])
    (w : L2Row n) (φ : NativeTest n) :
    ⟪w, adjointTest (fun i j ↦ h ^ 2 • A i j) (asGlobalTest φ)⟫_ℝ =
      h ^ 2 * (∑ i, ∑ j,
        (⟪J (.inr (.inr (i,j))) [] • w, nativeTestJetLinear [j,i] φ⟫_ℝ +
          ⟪J (.inr (.inr (i,j))) [j] • w, nativeTestJetLinear [i] φ⟫_ℝ)) := by
  have hb (i j : Fin n) : coefficientBase (h ^ 2 • A i j) = h ^ 2 • J (.inr (.inr (i,j))) [] := by
    change h ^ 2 • coefficientBase (A i j) = _
    rw [hA0]
  have hd (i j : Fin n) : coefficientDerivative (h ^ 2 • A i j) j = h ^ 2 • J (.inr (.inr (i,j))) [j] := by
    change h ^ 2 • coefficientDerivative (A i j) j = _
    rw [hA1]
  change ⟪w, ∑ i, ∑ j,
    (coefficientBase (h ^ 2 • A i j) • testJetLp (asGlobalTest φ) [j,i] +
      coefficientDerivative (h ^ 2 • A i j) j • testJetLp (asGlobalTest φ) [i])⟫_ℝ = _
  simp only [inner_sum, inner_add_right, hb, hd, Lp.smul_assoc, real_inner_smul_right,
    ← inner_lpSMul_left_eq_right, nativeTestJetLinear_eq]
  simp only [Finset.mul_sum, mul_add]

theorem native_adjoint_full_integral_equation
    (hΩ : MeasurableSet Ω) (h : ℝ)
    (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (A : Fin n → Fin n → Coefficient n)
    (hA0 : ∀ i j, coefficientBase (A i j) = J (.inr (.inr (i,j))) [])
    (hA1 : ∀ i j, coefficientDerivative (A i j) j = J (.inr (.inr (i,j))) [j])
    (u f : DerivLp n 2 Ω)
    (heq : ∀ φ : NativeTest n, tsupport φ.toFun ⊆ Ω →
      ⟪u, nativeFormalAdjointRow h (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
        (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
        (restrictDerivLp (subset_univ Ω) (J (.inl ()) [])) φ⟫_ℝ =
          ⟪f, domainJetRow Ω [] φ⟫_ℝ) :
    HasFullIntegralEquation hΩ (fun i j ↦ h ^ 2 • A i j) (nativeAdjointFirst h J) (nativeAdjointZero h J) u f := by
  intro φ hφ
  have hglob :
      ⟪zeroExtendLp hΩ u, nativeFormalAdjointRow (Ω := univ) h
        (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
        (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _) (J (.inl ()) []) φ.1⟫_ℝ =
      ⟪zeroExtendLp hΩ f, nativeTestJetLinear [] φ.1⟫_ℝ := by
    rw [inner_zeroExtendLp_eq_inner_restrict, nativeFormalAdjointRow_restrict hΩ,
      inner_zeroExtendLp_eq_inner_restrict]
    exact heq φ.1 hφ
  rw [inner_nativeFormalAdjointRow_L2 h F hF J hJ,
    ← inner_adjointTest_scaledGraph h A J hA0 hA1] at hglob
  simp only [nativeTestJetLinear_eq] at hglob
  rw [inner_zeroExtend_adjointTest] at hglob
  simp only [inner_multiplier_zeroExtend_testJet, inner_zeroExtend_testJet] at hglob
  exact hglob

theorem exists_H1_cutoff_of_native_adjoint_L2
    (hΩ : MeasurableSet Ω) (h : ℝ) (hh : 0 < h)
    (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (A : Fin n → Fin n → Coefficient n)
    (hA0 : ∀ i j, coefficientBase (A i j) = J (.inr (.inr (i,j))) [])
    (hA1 : ∀ i j, coefficientDerivative (A i j) j = J (.inr (.inr (i,j))) [j])
    {alpha : ℝ} (hEll : AEUniformlyElliptic (fun i j ↦ coefficientBase (A i j)) alpha)
    (u f : DerivLp n 2 Ω)
    (heq : ∀ φ : NativeTest n, tsupport φ.toFun ⊆ Ω →
      ⟪u, nativeFormalAdjointRow h (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
        (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
        (restrictDerivLp (subset_univ Ω) (J (.inl ()) [])) φ⟫_ℝ =
          ⟪f, domainJetRow Ω [] φ⟫_ℝ)
    (χ : NativeTest n) (hχ : tsupport χ.toFun ⊆ Ω) :
    ∃ U : H¹(ℝ^n), wkpCoordinateCLM (baseIndex n 1) U =
      testJetTop (asGlobalTest χ) [] • zeroExtendLp hΩ u := by
  have hphys := aeUniformlyElliptic_pos_smul (fun i j ↦ coefficientBase (A i j)) hEll (pow_pos hh 2)
  have hphys' : ∀ᵐ x ∂domainMeasure n univ, ∀ ξ : Fin n → ℝ,
      (h ^ 2 * alpha) * ∑ i, (ξ i) ^ 2 ≤
        ∑ i, ∑ j, coefficientBase (h ^ 2 • A i j) x * ξ j * ξ i := by
    have hproj (i j : Fin n) : coefficientBase (h ^ 2 • A i j) = h ^ 2 • coefficientBase (A i j) := by
      rfl
    filter_upwards [hphys.2] with x hx
    intro ξ
    simp only [hproj]
    simpa only [pow_two] using hx ξ
  exact exists_H1_cutoff_of_full_integral_equation hΩ (fun i j ↦ h ^ 2 • A i j)
    (mul_pos (pow_pos hh 2) hEll.1) hphys' (nativeAdjointFirst h J) (nativeAdjointZero h J) u f
    (native_adjoint_full_integral_equation hΩ h F hF J hJ A hA0 hA1 u f heq) (asGlobalTest χ) hχ

end WeightedCalderon.Friedrichs
