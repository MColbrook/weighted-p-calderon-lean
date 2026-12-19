module

public import GreenProductTestSections
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product Green identity from actual column point-source laws

A generic Fubini bridge for the literal first-variable negative DJ divergence.
Its two analytic premises are joint local Lebesgue L1 and the displayed
per-pole compact-test law. Concrete actual-kernel applications discharge both
premises in separate modules; this generic bridge is not a certificate-based
replacement of a source theorem.

All product and diagonal integrals in the conclusion are proved integrable.
Reuse: pinned Mathlib Fubini and the actual compact test operator/section
construction. New proof: Codex AI.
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

theorem first_product_green_equation_of_columns
    (Ω : TopologicalSpace.Opens (Space n))
    (R : Set (Space n)) (hR : IsOpen R) (hRΩ : R ⊆ (Ω : Set (Space n)))
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (K : Space n × Space n → ℝ) (hK : LocallyIntegrableOn K (R ×ˢ R))
    (hpoint : ∀ q ∈ R, ∀ ψ : SobolevSpace.GraphSpace.TestFunctionOn n R,
      Integrable (fun x => K (x,q) * (-(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient ψ.1.toFun z) i) x)))
          (domainMeasure Ω) ∧
      (∫ x, K (x,q) * (-(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient ψ.1.toFun z) i) x))
          ∂domainMeasure Ω) = ψ.1.toFun q)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space n => φ (x,x)) ∧
      Integrable (fun z => K z * firstProductForcing p γ a φ z) ∧
      (∫ z, K z * firstProductForcing p γ a φ z) =
        ∫ x : Space n, φ (x,x) := by
  have hi : Integrable (fun z => K z * firstProductForcing p γ a φ z) := by
    convert (firstProductTestForcing R hR p γ a hγ ha hne φ).integrable_smul hK using 1
    funext z
    simp only [smul_eq_mul,mul_comm]
    rfl
  have hsupp := (firstProductForcing_smooth_compact R hR p γ a hγ ha hne φ).2.2
  have hzero (z : Space n × Space n) (hz : z ∉ R ×ˢ R) :
      firstProductForcing p γ a φ z = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := firstProductForcing p γ a φ)
      (fun hh => hz (φ.tsupport_subset (hsupp hh)))
  have hinner (y : Space n) :
      (∫ x, K (x,y) * firstProductForcing p γ a φ (x,y)) = φ (y,y) := by
    by_cases hy : y ∈ R
    · let ψ := productTestSliceOn R hR φ y
      have hforce (x : Space n) : firstProductForcing p γ a φ (x,y) =
          -(∑ i : Fin n, PDE.partialDeriv i
            (fun z => fluxDerivative p (γ z) (a z) (gradient ψ.1.toFun z) i) x) :=
        firstProductForcing_eq_slice R hR p γ a hγ ha hne φ x y
      have hp := hpoint y hy ψ
      have hrestrict :
          (∫ x, K (x,y) * firstProductForcing p γ a φ (x,y)) =
            ∫ x, K (x,y) * firstProductForcing p γ a φ (x,y) ∂domainMeasure Ω := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [hzero (x,y) (fun hz => hx (hRΩ hz.1)),mul_zero]
      calc
        _ = ∫ x, K (x,y) * firstProductForcing p γ a φ (x,y) ∂domainMeasure Ω :=
          hrestrict
        _ = ∫ x, K (x,y) * (-(∑ i : Fin n, PDE.partialDeriv i
              (fun z => fluxDerivative p (γ z) (a z) (gradient ψ.1.toFun z) i) x))
                ∂domainMeasure Ω := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => congrArg (fun t : ℝ => K (x,y)*t) (hforce x)
        _ = φ (y,y) := hp.2
    · have hφ : φ (y,y) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := (φ : Space n × Space n → ℝ))
          (fun hh => hy (φ.tsupport_subset hh).2)
      have hz (x : Space n) : firstProductForcing p γ a φ (x,y) = 0 :=
        hzero (x,y) (fun hh => hy hh.2)
      simp only [hz,mul_zero,integral_zero,hφ]
  have hiprod : Integrable (fun z => K z * firstProductForcing p γ a φ z)
      ((volume : Measure (Space n)).prod volume) := by
    simpa only [Measure.volume_eq_prod] using hi
  refine ⟨productTestDiagonal_integrable R hR φ,hi,?_⟩
  calc
    _ = ∫ y : Space n, ∫ x : Space n,
        K (x,y) * firstProductForcing p γ a φ (x,y) := by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod_symm (fun z => K z * firstProductForcing p γ a φ z) hiprod)
    _ = ∫ y : Space n, φ (y,y) := integral_congr_ae (Eventually.of_forall hinner)

end WeightedCalderon.GreenSource
