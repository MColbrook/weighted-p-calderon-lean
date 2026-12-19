module

public import SourceExtension
public import ContinuousWeakFlux

/-!
# Original local positive weights and fixed physical test domains

The given weight is smooth and positive only on its arbitrary open region.
A compact logarithm and a fixed relatively compact physical neighbourhood
are constructed, with exact weight agreement on the whole closed domain.
Actual compact gradient tests then transfer from exp(c) to the original
weight without any assumption about that weight outside its region.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem exists_compact_log_fixed_domain
    (O : Set (Space n)) (hO : IsOpen O) (K : Set (Space n)) (hK : IsCompact K) (hKO : K ⊆ O)
    (γ : Space n → ℝ) (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x) :
    ∃ (c : Space n → ℝ) (U : TopologicalSpace.Opens (Space n)),
      ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ O ∧
      K ⊆ (U : Set (Space n)) ∧ IsCompact (closure (U : Set (Space n))) ∧
      closure (U : Set (Space n)) ⊆ O ∧
      (∀ x ∈ closure (U : Set (Space n)), Real.exp (c x) = γ x) ∧
      ContDiff ℝ ∞ (fun x => Real.exp (c x)) ∧ (∀ x, 0 < Real.exp (c x)) := by
  obtain ⟨L, hLc, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨c, W, hc, hcc, hcs, hW, hLW, hWO, hmatch, hexp, hpos⟩ :=
    Extension.exists_compact_log_extension L O hLc hO hLO γ hγ hγpos
  let U : TopologicalSpace.Opens (Space n) := ⟨interior L, isOpen_interior⟩
  have hclosed : closure (U : Set (Space n)) ⊆ L :=
    hLc.isClosed.closure_subset_iff.mpr interior_subset
  exact ⟨c, U, hc, hcc, hcs, hKL, hLc.of_isClosed_subset isClosed_closure hclosed,
    hclosed.trans hLO, fun x hx => hmatch x (hLW (hclosed hx)), hexp, hpos⟩

theorem gradient_test_integral_eq_of_weight_eqOn (p : ℝ)
    (U : TopologicalSpace.Opens (Space n)) (γ η u : Space n → ℝ)
    (hmatch : EqOn γ η (U : Set (Space n))) (φ : SmoothTest U) :
    (∫ x : Space n, ⟪flux p (γ x) (gradient u x), gradient (φ : Space n → ℝ) x⟫_ℝ) =
      ∫ x : Space n, ⟪flux p (η x) (gradient u x), gradient (φ : Space n → ℝ) x⟫_ℝ := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ U
  · change ⟪flux p (γ x) (gradient u x), gradient (φ : Space n → ℝ) x⟫_ℝ = _
    rw [hmatch hx]
  · have hout : x ∉ tsupport (φ : Space n → ℝ) := fun h => hx (φ.tsupport_subset h)
    have hz : gradient (φ : Space n → ℝ) x = 0 := by
      change (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ (φ : Space n → ℝ) x) = 0
      rw [fderiv_of_notMem_tsupport ℝ hout, map_zero]
    simp only [hz, inner_zero_right]

theorem weighted_gradient_test_equation_restrict_of_weight_eq
    (p : ℝ) (U V : TopologicalSpace.Opens (Space n))
    (hUV : (U : Set (Space n)) ⊆ (V : Set (Space n))) (γ η u : Space n → ℝ)
    (hmatch : EqOn γ η (U : Set (Space n)))
    (heq : ∀ φ : SmoothTest V,
      (∫ x : Space n, ⟪flux p (η x) (gradient u x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0) :
    ∀ φ : SmoothTest U,
      (∫ x : Space n, ⟪flux p (γ x) (gradient u x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0 := by
  intro φ
  let ψ : SmoothTest V := ⟨(φ : Space n → ℝ), φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans hUV⟩
  rw [gradient_test_integral_eq_of_weight_eqOn p U γ η u hmatch φ]
  exact heq ψ


end WeightedCalderon.Nonlinear
