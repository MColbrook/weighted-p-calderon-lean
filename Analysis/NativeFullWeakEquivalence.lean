module

public import NativeFullWeak

/-!
# Equivalence between native full weak equations and true adjoint tests

The reverse implication evaluates the actual H10 equation on compact
smooth tests and uses the proved H1 integration-by-parts identities. It
complements NativeFullWeak without requiring a classical representative
of the unknown, and establishes the literal equivalence of formulations.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem nativeFormalAdjoint_of_fullWeak
    (hΩ : IsOpen Ω) (h : ℝ) (u : H¹(Ω))
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (A : Fin n → Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i j β, (A i j β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (a i j))
    (b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (B : Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hB : ∀ i β, (B i β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (b i))
    (c : DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (hu : IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ Ω) (A i j []))
      (nativeDivergenceDrift (Ω := Ω) h A B) (-c) (-f) u)
    (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ Ω) :
    ⟪wkpBaseCoordinateCLM u, nativeFormalAdjointRow h a ha b hb c φ⟫_ℝ =
      ⟪f, domainJetRow Ω [] φ⟫_ℝ := by
  let ψ : TestFunctionOn n Ω := ⟨φ, hφ⟩
  have hv := hu.equation (testFunctionToH10 ψ)
  rw [← domainJetRow_domain_test_base ψ] at hv
  simp only [← domainJetRow_domain_test_first ψ] at hv
  have hp : (∑ i, ∑ j,
      ⟪(h ^ 2 • restrictDerivLp (subset_univ Ω) (A i j [])) • wkpCoordinateCLM (singleDerivIndex n j) u,
        domainJetRow Ω [i] φ⟫_ℝ) =
      h ^ 2 * (∑ i, ∑ j,
        ⟪restrictDerivLp (subset_univ Ω) (A i j []) • wkpCoordinateCLM (singleDerivIndex n j) u,
          domainJetRow Ω [i] φ⟫_ℝ) := by
    simp only [Lp.smul_assoc, real_inner_smul_left, ← Finset.mul_sum]
  have hd := nativeDivergenceDrift_pairing h A B
    (fun j ↦ wkpCoordinateCLM (singleDerivIndex n j) u) (domainJetRow Ω [] φ)
  change (∑ i, ∑ j,
      ⟪(h ^ 2 • restrictDerivLp (subset_univ Ω) (A i j [])) • wkpCoordinateCLM (singleDerivIndex n j) u,
        domainJetRow Ω [i] φ⟫_ℝ) +
      (∑ i, ⟪nativeDivergenceDrift (Ω := Ω) h A B i • wkpCoordinateCLM (singleDerivIndex n i) u,
        domainJetRow Ω [] φ⟫_ℝ) +
      ⟪(-c) • wkpBaseCoordinateCLM u, domainJetRow Ω [] φ⟫_ℝ =
        ⟪-f, domainJetRow Ω [] φ⟫_ℝ at hv
  rw [hp, hd] at hv
  simp only [Lp.neg_smul, inner_neg_left] at hv
  rw [inner_nativeFormalAdjointRow hΩ.measurableSet h u a ha A hA b hb B hB c φ hφ]
  linarith

set_option maxHeartbeats 1500000 in
theorem fullWeak_iff_nativeFormalAdjoint
    (hΩ : IsOpen Ω) (h : ℝ) (u : H¹(Ω))
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (A : Fin n → Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i j β, (A i j β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (a i j))
    (b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (B : Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hB : ∀ i β, (B i β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (b i))
    (c : DerivLp n ∞ Ω) (f : DerivLp n 2 Ω) :
    IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ Ω) (A i j []))
      (nativeDivergenceDrift (Ω := Ω) h A B) (-c) (-f) u ↔
    ∀ (φ : NativeTest n), tsupport φ.toFun ⊆ Ω →
      ⟪wkpBaseCoordinateCLM u, nativeFormalAdjointRow h a ha b hb c φ⟫_ℝ =
        ⟪f, domainJetRow Ω [] φ⟫_ℝ := by
  exact ⟨nativeFormalAdjoint_of_fullWeak hΩ h u a ha A hA b hb B hB c f,
    fullWeak_of_nativeFormalAdjoint hΩ h u a ha A hA b hb B hB c f⟩


end WeightedCalderon.Friedrichs
