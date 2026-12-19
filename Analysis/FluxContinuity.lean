module

public import NonlinearFirstVariation

/-!
# Continuity and genuine local integrability of the p-flux at critical points

All real p>1, including 1<p<2, are covered. The flux is not assumed to be
classically differentiable at zero. Its exact norm identity proves
continuity there and yields meaningful compact-test integral pairings.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

section Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem norm_flux_unit_of_gt_one (p : ℝ) (hp : 1 < p) (q : E) :
    ‖flux p 1 q‖ = ‖q‖ ^ (p - 1) := by
  by_cases hq : q = 0
  · simp [flux, hq, Real.zero_rpow (sub_pos.mpr hp).ne']
  · simp only [flux, one_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg q) (p - 2))]
    rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hq)]
    congr 1
    ring

theorem continuous_flux_unit (p : ℝ) (hp : 1 < p) : Continuous (flux p (1 : ℝ) : E → E) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q = 0
  · subst q
    have hpower : Continuous (fun q : E => ‖q‖ ^ (p - 1)) :=
      (Real.continuous_rpow_const (sub_pos.mpr hp).le).comp continuous_norm
    have ht := hpower.tendsto (0 : E)
    simp only [norm_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] at ht
    have hnorm : Tendsto (fun q : E => ‖flux p 1 q‖) (nhds 0) (nhds 0) := by
      simpa only [norm_flux_unit_of_gt_one p hp] using ht
    have hf : Tendsto (flux p (1 : ℝ) : E → E) (nhds 0) (nhds 0) :=
      (tendsto_zero_iff_norm_tendsto_zero).mpr hnorm
    change Tendsto (flux p (1 : ℝ) : E → E) (nhds 0) (nhds (flux p 1 (0 : E)))
    simpa only [flux, smul_zero] using hf
  · exact (contDiffAt_flux p 1 q hq (n := ∞)).continuousAt

theorem continuous_weighted_flux {D : Type} [TopologicalSpace D] (p : ℝ) (hp : 1 < p)
    (γ : D → ℝ) (g : D → E) (hγ : Continuous γ) (hg : Continuous g) :
    Continuous (fun x => flux p (γ x) (g x)) := by
  have hprod : Continuous (fun x => γ x • flux p 1 (g x)) :=
    hγ.smul ((continuous_flux_unit p hp).comp hg)
  convert! hprod using 1
  funext x
  simp only [flux, one_mul, smul_smul]

end Flux

variable {n : ℕ}

theorem locallyIntegrable_weighted_gradient_flux (p : ℝ) (hp : 1 < p)
    (γ u : Space n → ℝ) (hγ : Continuous γ) (hu : ContDiff ℝ ∞ u) :
    LocallyIntegrable (fun x => flux p (γ x) (gradient u x)) volume :=
  (continuous_weighted_flux p hp γ (gradient u) hγ (gradient_contDiff u hu).continuous).locallyIntegrable

theorem hasCompactSupport_gradient (φ : Space n → ℝ) (hc : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) := by
  change HasCompactSupport (fun x => (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ φ x))
  exact (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Space n)).symm) (by simp)

theorem integrable_weighted_gradient_flux_testPairing (p : ℝ) (hp : 1 < p)
    (γ u : Space n → ℝ) (hγ : Continuous γ) (hu : ContDiff ℝ ∞ u)
    (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => ⟪flux p (γ x) (gradient u x), gradient φ x⟫_ℝ) volume := by
  have hflux : Continuous (fun x => flux p (γ x) (gradient u x)) :=
    continuous_weighted_flux p hp γ _ hγ (gradient_contDiff u hu).continuous
  have hgrad := hasCompactSupport_gradient φ hc
  have hs : HasCompactSupport (fun x => ⟪flux p (γ x) (gradient u x), gradient φ x⟫_ℝ) := by
    apply HasCompactSupport.of_support_subset_isCompact hgrad
    intro x hx
    by_contra hn
    have hz : gradient φ x = 0 := image_eq_zero_of_notMem_tsupport hn
    change ⟪flux p (γ x) (gradient u x), gradient φ x⟫_ℝ ≠ 0 at hx
    exact hx (by simp only [hz, inner_zero_right])
  exact (hflux.inner (gradient_contDiff φ hφ).continuous).integrable_of_hasCompactSupport hs

end

end WeightedCalderon.Profile
