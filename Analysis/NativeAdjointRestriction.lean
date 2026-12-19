module

public import NativeAdjointExpansion

/-!
# Literal L2 adjoint equations restrict to inner domains

Only the compact test support is used. Actual classical jets vanish
outside that support, so their Bochner integrals over the larger domain
are exactly the corresponding restricted-domain integrals. The L2 state
need not have any derivative.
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

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem inner_domainJetRow_restrict (hN : MeasurableSet N) (hNΩ : N ⊆ Ω)
    (u : DerivLp n 2 Ω) (α : List (Fin n)) (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ N) :
    ⟪u, domainJetRow Ω α φ⟫_ℝ =
      ⟪restrictDerivLp hNΩ u, domainJetRow N α φ⟫_ℝ := by
  rw [inner_domainJetRow_eq_integral, inner_domainJetRow_eq_integral]
  have hind : N.indicator (fun x ↦ u x * PDE.iteratedPartialDeriv α φ.toFun x) =
      (fun x ↦ u x * PDE.iteratedPartialDeriv α φ.toFun x) := by
    funext x
    by_cases hx : x ∈ N
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hz : PDE.iteratedPartialDeriv α φ.toFun x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht ↦ hx
          (hφ ((SobolevSpace.tsupport_iteratedPartialDeriv_subset_tsupport α φ.toFun) ht)))
      rw [hz, mul_zero]
  calc
    _ = ∫ x, N.indicator (fun y ↦ u y * PDE.iteratedPartialDeriv α φ.toFun y) x ∂domainMeasure n Ω := by rw [hind]
    _ = ∫ x in N, u x * PDE.iteratedPartialDeriv α φ.toFun x ∂domainMeasure n Ω := integral_indicator hN
    _ = ∫ x, u x * PDE.iteratedPartialDeriv α φ.toFun x ∂domainMeasure n N := by
      simp only [domainMeasure, Measure.restrict_restrict hN, inter_eq_left.mpr hNΩ]
    _ = _ := integral_congr_ae (by
      filter_upwards [restrictDerivLp_apply_ae hNΩ u] with x hx
      rw [hx])

theorem inner_nativeFormalAdjointRow_restrict
    (hΩ : MeasurableSet Ω) (hN : MeasurableSet N) (hNΩ : N ⊆ Ω)
    (h : ℝ) (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (u : DerivLp n 2 Ω) (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ N) :
    ⟪u, nativeFormalAdjointRow (Ω := Ω) h
      (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
      (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
      (restrictDerivLp (subset_univ Ω) (J (.inl ()) [])) φ⟫_ℝ =
    ⟪restrictDerivLp hNΩ u, nativeFormalAdjointRow (Ω := N) h
      (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
      (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
      (restrictDerivLp (subset_univ N) (J (.inl ()) [])) φ⟫_ℝ := by
  have hzΩ := domainJetRow_coefficient_base hΩ (F (.inl ())) (hF _) (J (.inl ())) (hJ _) φ
  have hzN := domainJetRow_coefficient_base hN (F (.inl ())) (hF _) (J (.inl ())) (hJ _) φ
  have hs (i j : Fin n) := inner_domainJetRow_restrict hN hNΩ u [j,i]
    (coefficientMultiplierLinear (F (.inr (.inr (i,j)))) (hF _) φ)
    ((coefficientMultiplierLinear_tsupport_subset _ _ φ).trans hφ)
  have hb (j : Fin n) := inner_domainJetRow_restrict hN hNΩ u [j]
    (coefficientMultiplierLinear (F (.inr (.inl j))) (hF _) φ)
    ((coefficientMultiplierLinear_tsupport_subset _ _ φ).trans hφ)
  have hc := inner_domainJetRow_restrict hN hNΩ u []
    (coefficientMultiplierLinear (F (.inl ())) (hF _) φ)
    ((coefficientMultiplierLinear_tsupport_subset _ _ φ).trans hφ)
  simp only [nativeFormalAdjointRow, inner_add_right, inner_sub_right, real_inner_smul_right, inner_sum]
  rw [← hzΩ, ← hzN]
  simp only [hs, hb, hc]

end WeightedCalderon.Friedrichs
