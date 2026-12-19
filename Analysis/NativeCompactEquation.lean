module

public import NativeFullWeak
public import NativeSupportNorm

/-!
# Every actual compact smooth state solves its literal operator equation

This module derives the full native weak equation for a genuine compact
smooth state by integration by parts. The right-hand side is the actual
nondivergence expression; no weak equation or estimate for that state is
assumed. This supplies the lower H2 estimate for the all-order induction.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def nativeTestH1 (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : NativeTest n) : H¹(Ω) :=
  globalTestFunctionToWkpOn (n := n) (k := 1) (p := (2 : ENNReal)) (Ω := Ω) φ

theorem nativeTestH1_base (φ : NativeTest n) :
    wkpBaseCoordinateCLM (nativeTestH1 Ω φ) = domainJetRow Ω [] φ := by
  apply Lp.ext
  have hb := globalTestFunctionToWkpOn_coordinate_ae (n := n) (k := 1) (p := (2 : ENNReal)) (Ω := Ω) φ (baseIndex n 1)
  simp only [baseIndex_toList, PDE.iteratedPartialDeriv] at hb
  exact hb.trans (domainJetRow_ae [] φ).symm

theorem nativeTestH1_first (φ : NativeTest n) (i : Fin n) :
    wkpCoordinateCLM (singleDerivIndex n i) (nativeTestH1 Ω φ) = domainJetRow Ω [i] φ := by
  apply Lp.ext
  have hb := globalTestFunctionToWkpOn_coordinate_ae (n := n) (k := 1) (p := (2 : ENNReal)) (Ω := Ω) φ (singleDerivIndex n i)
  simp only [singleDerivIndex_toList] at hb
  exact hb.trans (domainJetRow_ae [i] φ).symm

theorem native_compact_IBP (φ ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) (i : Fin n) :
    ⟪domainJetRow Ω [] φ, domainJetRow Ω [i] ψ⟫_ℝ =
      -⟪domainJetRow Ω [i] φ, domainJetRow Ω [] ψ⟫_ℝ := by
  have hh := native_H1_test_IBP (nativeTestH1 Ω φ) i ψ hψ
  simpa only [nativeTestH1_base, nativeTestH1_first] using hh

theorem native_compact_principal_IBP (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β a)
    (φ ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) (i j : Fin n) :
    ⟪restrictDerivLp (subset_univ Ω) (A []) • domainJetRow Ω [j] φ,
      domainJetRow Ω [i] ψ⟫_ℝ =
      -⟪restrictDerivLp (subset_univ Ω) (A []) • domainJetRow Ω [i,j] φ,
        domainJetRow Ω [] ψ⟫_ℝ -
      ⟪restrictDerivLp (subset_univ Ω) (A [i]) • domainJetRow Ω [j] φ,
        domainJetRow Ω [] ψ⟫_ℝ := by
  have heq := native_compact_IBP (coefficientMultiplierLinear a ha (derivativeTestLinear [j] φ)) ψ hψ i
  rw [domainJetRow_coefficient_base hΩ a ha A hA,
    domainJetRow_coefficient_first hΩ a ha A hA] at heq
  simp only [domainJetRow_derivative, List.nil_append, List.singleton_append, inner_add_left] at heq
  linarith

def nativeNondivergenceRow (h : ℝ)
    (A : Fin n → Fin n → List (Fin n) → DerivLp n ∞ univ)
    (B : Fin n → List (Fin n) → DerivLp n ∞ univ)
    (c : DerivLp n ∞ Ω) (φ : NativeTest n) : DerivLp n 2 Ω :=
  h ^ 2 • (∑ i, ∑ j, restrictDerivLp (subset_univ Ω) (A i j []) • domainJetRow Ω [i,j] φ) +
    h • (∑ j, restrictDerivLp (subset_univ Ω) (B j []) • domainJetRow Ω [j] φ) +
      c • domainJetRow Ω [] φ

theorem native_compact_fullWeak
    (hΩ : IsOpen Ω) (h : ℝ)
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (A : Fin n → Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i j β, (A i j β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (a i j))
    (B : Fin n → List (Fin n) → DerivLp n ∞ univ)
    (c : DerivLp n ∞ Ω) (φ : NativeTest n) :
    IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ Ω) (A i j []))
      (nativeDivergenceDrift (Ω := Ω) h A B) (-c) (-nativeNondivergenceRow h A B c φ)
      (nativeTestH1 Ω φ) := by
  apply interiorFullWeak_of_compact_pairings hΩ
  intro ψ
  rw [← domainJetRow_domain_test_base ψ]
  simp only [nativeTestH1_base, nativeTestH1_first, ← domainJetRow_domain_test_first ψ]
  have hs (i j : Fin n) := native_compact_principal_IBP hΩ.measurableSet
    (a i j) (ha i j) (A i j) (hA i j) φ ψ.1 ψ.property i j
  have hd := nativeDivergenceDrift_pairing h A B
    (fun j ↦ domainJetRow Ω [j] φ) (domainJetRow Ω [] ψ.1)
  simp only [Lp.smul_assoc, real_inner_smul_left, hs, hd, Lp.neg_smul, inner_neg_left,
    nativeNondivergenceRow, inner_add_left, sum_inner, real_inner_smul_left,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end WeightedCalderon.Friedrichs
