module

public import WeakPiolaTransform

/-!
# Actual compact-test equivalence under Piola pushforward

No derivative of the flux is assumed. The actual compact tests pull back
through the proved smooth homeomorphism, and the Jacobian integral
identity gives both directions. For locally integrable fluxes these are
the distributional divergence equations; the statement itself records the
literal test pairings and does not silently assume local integrability.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

def VanishingFluxTestPairings (U : Set (Space n)) (Z : Space n → Space n) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x : Space n, ⟪Z x, gradient φ x⟫_ℝ) = 0

theorem compactSupport_comp_homeomorph (e : Space n ≃ₜ Space n)
    (φ : Space n → ℝ) (hc : HasCompactSupport φ) :
    HasCompactSupport (fun x => φ (e x)) ∧
      tsupport (fun x => φ (e x)) ⊆ e ⁻¹' tsupport φ := by
  let K : Set (Space n) := e.symm '' tsupport φ
  have hK : IsCompact K := hc.image e.symm.continuous
  have hs : Function.support (fun x => φ (e x)) ⊆ K := by
    intro x hx
    exact ⟨e x, subset_tsupport φ hx, e.symm_apply_apply x⟩
  have hKs : K ⊆ e ⁻¹' tsupport φ := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [mem_preimage, e.apply_symm_apply] using hy
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK hs, ?_⟩
  change closure (Function.support (fun x => φ (e x))) ⊆ _
  exact (closure_minimal hs hK.isClosed).trans hKs

theorem vanishingFluxTestPairings_Piola_iff
    (e : Space n ≃ₜ Space n) (he : ContDiff ℝ ∞ (e : Space n → Space n))
    (hei : ContDiff ℝ ∞ (e.symm : Space n → Space n))
    (hdet : ∀ x, 0 < (fderiv ℝ (e : Space n → Space n) x).det)
    (U : Set (Space n)) (Z : Space n → Space n) :
    VanishingFluxTestPairings (e ⁻¹' U) Z ↔
      VanishingFluxTestPairings U (diffeomorphFluxPushforward e Z) := by
  constructor
  · intro hZ φ hφ hc hs
    rw [integral_Piola_pairing e he hdet Z φ hφ]
    obtain ⟨hcp, hsp⟩ := compactSupport_comp_homeomorph e φ hc
    exact hZ _ (hφ.comp he) hcp (hsp.trans (preimage_mono hs))
  · intro hW ψ hψ hc hs
    let φ : Space n → ℝ := fun y => ψ (e.symm y)
    have hφ : ContDiff ℝ ∞ φ := hψ.comp hei
    obtain ⟨hφc, hφs⟩ := compactSupport_comp_homeomorph e.symm ψ hc
    have hφU : tsupport φ ⊆ U := by
      intro y hy
      have hy' := hs (hφs hy)
      simpa only [mem_preimage, e.apply_symm_apply] using hy'
    have hz := hW φ hφ hφc hφU
    rw [integral_Piola_pairing e he hdet Z φ hφ] at hz
    have heq : (fun x => φ (e x)) = ψ := by
      funext x
      simp only [φ, e.symm_apply_apply]
    rw [heq] at hz
    exact hz

theorem vanishingFluxTestPairings_iff_smoothTests (Ω : TopologicalSpace.Opens (Space n))
    (Z : Space n → Space n) :
    VanishingFluxTestPairings Ω Z ↔
      ∀ φ : SmoothTest Ω, (∫ x : Space n, ⟪Z x, gradient (φ : Space n → ℝ) x⟫_ℝ) = 0 := by
  constructor
  · intro h φ
    exact h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  · intro h φ hf hc hs
    let ψ : SmoothTest Ω :=
      { toFun := φ
        contDiff' := hf
        hasCompactSupport' := hc
        tsupport_subset' := hs }
    exact h ψ

def homeomorphPreimageTestDomain (e : Space n ≃ₜ Space n)
    (Ω : TopologicalSpace.Opens (Space n)) : TopologicalSpace.Opens (Space n) :=
  ⟨e ⁻¹' (Ω : Set (Space n)), Ω.isOpen.preimage e.continuous⟩

theorem smoothTest_Piola_zero_iff
    (e : Space n ≃ₜ Space n) (he : ContDiff ℝ ∞ (e : Space n → Space n))
    (hei : ContDiff ℝ ∞ (e.symm : Space n → Space n))
    (hdet : ∀ x, 0 < (fderiv ℝ (e : Space n → Space n) x).det)
    (Ω : TopologicalSpace.Opens (Space n)) (Z : Space n → Space n) :
    (∀ φ : SmoothTest (homeomorphPreimageTestDomain e Ω),
      (∫ x : Space n, ⟪Z x, gradient (φ : Space n → ℝ) x⟫_ℝ) = 0) ↔
    (∀ φ : SmoothTest Ω,
      (∫ y : Space n, ⟪diffeomorphFluxPushforward e Z y, gradient (φ : Space n → ℝ) y⟫_ℝ) = 0) := by
  rw [← vanishingFluxTestPairings_iff_smoothTests, ← vanishingFluxTestPairings_iff_smoothTests]
  exact vanishingFluxTestPairings_Piola_iff e he hei hdet Ω Z

end

end WeightedCalderon.Profile
