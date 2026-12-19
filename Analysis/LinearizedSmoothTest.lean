module

public import UniformTestForcing

/-!
# Actual linear forcing on native smooth compact scalar tests

This adapts the already proved compact DJ forcing to the native test space
on an open set. Its values are the literal negative DJ divergence. Linearity
is proved from the actual Frechet derivative and the fixed linear DJ tensor.
Support and true locally-integrable-kernel pairing are inherited as theorems.
No inverse, point-source law or solution certificate is a premise.
New assembly: Codex AI. Attributed compact calculus and Mathlib
Frechet/continuous-linear-map proofs from the imports are reused unchanged.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

def smoothTestAsSupported (R : Set (Space n)) (hR : IsOpen R)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n))) :
    TestFunctionOn n R :=
  ⟨⟨(φ : Space n → ℝ),φ.contDiff,φ.hasCompactSupport,subset_univ _⟩,φ.tsupport_subset⟩

def smoothLinearizedForcing
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n))) :
    SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n)) :=
  uniformTestForcing R hR p γ a hγ ha hne (smoothTestAsSupported R hR φ)

theorem smoothLinearizedForcing_apply
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n))) (x : Space n) :
    smoothLinearizedForcing R hR p γ a hγ ha hne φ x =
      -(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z)
          (gradient (φ : Space n → ℝ) z) i) x) :=
  uniformTestForcing_apply R hR p γ a hγ ha hne (smoothTestAsSupported R hR φ) x

theorem smoothLinearizedForcing_tsupport_subset
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n))) :
    tsupport (smoothLinearizedForcing R hR p γ a hγ ha hne φ : Space n → ℝ) ⊆
      tsupport (φ : Space n → ℝ) :=
  uniformTestForcing_tsupport_subset R hR p γ a hγ ha hne (smoothTestAsSupported R hR φ)

theorem smoothLinearizedForcing_add
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ ψ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n))) :
    smoothLinearizedForcing R hR p γ a hγ ha hne (φ+ψ) =
      smoothLinearizedForcing R hR p γ a hγ ha hne φ +
        smoothLinearizedForcing R hR p γ a hγ ha hne ψ := by
  have hgrad (x : Space n) :
      gradient (fun z => φ z + ψ z) x =
        gradient (φ : Space n → ℝ) x + gradient (ψ : Space n → ℝ) x := by
    have hd : fderiv ℝ (fun z => φ z + ψ z) x =
        fderiv ℝ (φ : Space n → ℝ) x + fderiv ℝ (ψ : Space n → ℝ) x :=
      ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.add
        (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    unfold gradient
    rw [hd,map_add]
  have hFi (i : Fin n) :
      uniformFluxTest R hR p γ a hγ ha hne (smoothTestAsSupported R hR (φ+ψ)) i =
        uniformFluxTest R hR p γ a hγ ha hne (smoothTestAsSupported R hR φ) i +
        uniformFluxTest R hR p γ a hγ ha hne (smoothTestAsSupported R hR ψ) i := by
    ext x
    change fluxDerivative p (γ x) (a x) (gradient (fun z => φ z+ψ z) x) i =
      fluxDerivative p (γ x) (a x) (gradient (φ : Space n → ℝ) x) i +
        fluxDerivative p (γ x) (a x) (gradient (ψ : Space n → ℝ) x) i
    rw [hgrad,map_add]
    rfl
  unfold smoothLinearizedForcing uniformTestForcing
  simp_rw [hFi,map_add]
  rw [Finset.sum_add_distrib]
  abel

theorem smoothLinearizedForcing_integrable_mul
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (g : Space n → ℝ) (hg : LocallyIntegrableOn g R)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n))) :
    Integrable (fun x => g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ x) := by
  simpa only [smul_eq_mul,mul_comm] using
    (smoothLinearizedForcing R hR p γ a hγ ha hne φ).integrable_smul hg

end WeightedCalderon.GreenSource
