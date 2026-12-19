module

public import GreenProductEquation

/-!
# Transposed product tests and the actual second-variable Green identity

Swapping both variables preserves actual compact smooth tests on R x R.
The second product forcing is the literal negative DJ divergence in y,
as verified by the section identity below. The generic Green identity
uses a genuine symmetric locally integrable kernel and its actual column
laws; concrete inverse-kernel applications discharge those premises.
Reuse: pinned Mathlib homeomorphisms, compact supports and product measure
invariance. New proofs: Codex AI.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

def productTestTranspose
    (R : Set (Space n)) (hR : IsOpen R)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    𝓓(kernelProductDomain R hR,ℝ) := by
  let f : Space n × Space n → ℝ := fun z => φ (z.2,z.1)
  have hc : HasCompactSupport f :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.prodComm _ _)
  have hs : tsupport f ⊆ Prod.swap '' tsupport (φ : Space n × Space n → ℝ) := by
    apply closure_minimal _ (φ.hasCompactSupport.image continuous_swap).isClosed
    intro z hz
    exact ⟨z.swap,subset_tsupport (φ : Space n × Space n → ℝ) hz,by cases z; rfl⟩
  refine ⟨f,φ.contDiff.comp (contDiff_snd.prodMk contDiff_fst),hc,?_⟩
  intro z hz
  obtain ⟨w,hw,heq⟩ := hs hz
  have hwR := φ.tsupport_subset hw
  rw [← heq]
  exact ⟨hwR.2,hwR.1⟩

def secondProductForcing
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (f : Space n × Space n → ℝ) (z : Space n × Space n) : ℝ :=
  firstProductForcing p γ a (fun w => f (w.2,w.1)) (z.2,z.1)

def secondProductTestForcing
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    𝓓(kernelProductDomain R hR,ℝ) :=
  productTestTranspose R hR
    (firstProductTestForcing R hR p γ a hγ ha hne (productTestTranspose R hR φ))

theorem secondProductForcing_eq_slice
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) (x y : Space n) :
    secondProductForcing p γ a φ (x,y) =
      -(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z)
          (gradient (fun w => φ (x,w)) z) i) y) := by
  exact firstProductForcing_eq_slice R hR p γ a hγ ha hne
    (productTestTranspose R hR φ) y x

theorem second_product_green_equation_of_symmetric_columns
    (Ω : TopologicalSpace.Opens (Space n))
    (R : Set (Space n)) (hR : IsOpen R) (hRΩ : R ⊆ (Ω : Set (Space n)))
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (K : Space n × Space n → ℝ) (hK : LocallyIntegrableOn K (R ×ˢ R))
    (hKs : ∀ x y, K (x,y) = K (y,x))
    (hpoint : ∀ q ∈ R, ∀ ψ : SobolevSpace.GraphSpace.TestFunctionOn n R,
      Integrable (fun x => K (x,q) * (-(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient ψ.1.toFun z) i) x)))
          (domainMeasure Ω) ∧
      (∫ x, K (x,q) * (-(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient ψ.1.toFun z) i) x))
          ∂domainMeasure Ω) = ψ.1.toFun q)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space n => φ (x,x)) ∧
      Integrable (fun z => K z * secondProductForcing p γ a φ z) ∧
      (∫ z, K z * secondProductForcing p γ a φ z) =
        ∫ x : Space n, φ (x,x) := by
  let ψ := productTestTranspose R hR φ
  have h := first_product_green_equation_of_columns Ω R hR hRΩ p γ a hγ ha hne K hK hpoint ψ
  have hs (z : Space n × Space n) :
      K z.swap * firstProductForcing p γ a ψ z.swap =
        K z * secondProductForcing p γ a φ z := by
    change K (z.2,z.1) * firstProductForcing p γ a ψ (z.2,z.1) = _
    rw [hKs z.2 z.1]
    rfl
  have hiprod : Integrable (fun z => K z * firstProductForcing p γ a ψ z)
      ((volume : Measure (Space n)).prod volume) := by
    simpa only [Measure.volume_eq_prod] using h.2.1
  have hi : Integrable (fun z => K z * secondProductForcing p γ a φ z) := by
    simpa only [Function.comp_def,hs,Measure.volume_eq_prod] using hiprod.swap
  refine ⟨productTestDiagonal_integrable R hR φ,hi,?_⟩
  calc
    _ = ∫ z, K z.swap * firstProductForcing p γ a ψ z.swap :=
      integral_congr_ae (Eventually.of_forall fun z => (hs z).symm)
    _ = ∫ z, K z * firstProductForcing p γ a ψ z := by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod_swap (μ := (volume : Measure (Space n))) (ν := volume)
          (fun z => K z * firstProductForcing p γ a ψ z))
    _ = ∫ x : Space n, φ (x,x) := h.2.2

end WeightedCalderon.GreenSource
