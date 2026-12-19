module

public import SmoothPowerReaction
public import PDE.Spaces.Sobolev.Calculus.Composition.HigherOrder.Differentiable

/-!
# Actual scalar Sobolev reactions and their quadratic remainder

This instantiates the attributed finite-family composition proof on actual
whole-space Hk graphs. The derivative at zero is proved to be scalar
multiplication by the real derivative. The norm estimate is a genuine
Sobolev Taylor estimate, with no operator-estimate assumption.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.Composition
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k : ℕ} [NeZero n]

abbrev WholeHk (n k : ℕ) := W^{k,2}(ℝ^n)

def scalarReactionFamily (f : ℝ → ℝ) (a : Fin 1 → ℝ) : ℝ := f (a 0)

theorem scalarReactionFamily_contDiff (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarReactionFamily f) :=
  hf.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)

def scalarSobolevReaction (hk : (n : ℝ) < 2 * (k : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (U : WholeHk n k) : WholeHk n k :=
  finiteComposition hk (scalarReactionFamily_contDiff f hf) hf0 (fun _ : Fin 1 => U)

theorem scalarSobolevReaction_ae (hk : (n : ℝ) < 2 * (k : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (U : WholeHk n k) :
    baseRepresentative (scalarSobolevReaction hk f hf hf0 U) =ᵐ[volume]
      (fun x => f (baseRepresentative U x)) :=
  finiteComposition_ae hk (scalarReactionFamily_contDiff f hf) hf0 (fun _ : Fin 1 => U)

theorem wholeHk_zero_representative :
    baseRepresentative (0 : WholeHk n k) =ᵐ[volume] (0 : ℝ^n → ℝ) := by
  simpa only [domainMeasure, Measure.restrict_univ] using
    (baseRepresentative_zero_ae (n := n) (k := k) (p := 2) (Ω := univ))

theorem scalarSobolevReaction_zero (hk : (n : ℝ) < 2 * (k : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) :
    scalarSobolevReaction hk f hf hf0 0 = 0 := by
  apply WkpSpaceOn.ext_of_base_ae isOpen_univ
  simp only [domainMeasure, Measure.restrict_univ]
  filter_upwards [scalarSobolevReaction_ae hk f hf hf0 0,
    wholeHk_zero_representative (n := n) (k := k)] with x hN hzero
  change baseRepresentative (scalarSobolevReaction hk f hf hf0 0) x =
    baseRepresentative (0 : WholeHk n k) x
  have hz : baseRepresentative (0 : WholeHk n k) x = 0 := by
    simpa only [Pi.zero_apply] using hzero
  rw [hN, hz, hf0]

theorem scalarReactionFamily_fderiv_zero (f : ℝ → ℝ) (r : ℝ)
    (hd : HasDerivAt f r 0) (a : Fin 1 → ℝ) :
    fderiv ℝ (scalarReactionFamily f) 0 a = r * a 0 := by
  let π : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hc := hd.hasFDerivAt.comp (0 : Fin 1 → ℝ) (π.hasFDerivAt (x := 0))
  change fderiv ℝ (f ∘ π) 0 a = _
  rw [hc.fderiv]
  simp [π, mul_comm]

theorem scalarSobolevReaction_derivative_zero
    (hk : (n : ℝ) < 2 * (k : ℝ)) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (hd : HasDerivAt f r 0) (U : WholeHk n k) :
    finiteCompositionDerivative hk (scalarReactionFamily_contDiff f hf)
      (0 : Fin 1 → WholeHk n k) (fun _ : Fin 1 => U) = r • U := by
  apply WkpSpaceOn.ext_of_base_ae isOpen_univ
  simp only [domainMeasure, Measure.restrict_univ]
  have hs := baseRepresentative_smul_ae r U
  simp only [domainMeasure, Measure.restrict_univ] at hs
  filter_upwards [finiteCompositionDerivative_ae hk (scalarReactionFamily_contDiff f hf)
      (0 : Fin 1 → WholeHk n k) (fun _ : Fin 1 => U),
    wholeHk_zero_representative (n := n) (k := k), hs] with x hD hzero hsmul
  change baseRepresentative (finiteCompositionDerivative hk
    (scalarReactionFamily_contDiff f hf) (0 : Fin 1 → WholeHk n k)
      (fun _ : Fin 1 => U)) x = baseRepresentative (r • U) x
  rw [hD, hsmul]
  have hz : (fun i : Fin 1 => baseRepresentative ((0 : Fin 1 → WholeHk n k) i) x) = 0 := by
    funext i
    exact hzero
  rw [hz, scalarReactionFamily_fderiv_zero f r hd]
  rfl

theorem norm_singleton_family (U : WholeHk n k) :
    ‖(fun _ : Fin 1 => U)‖ = ‖U‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr (fun i => le_rfl)
  · exact norm_le_pi_norm (fun _ : Fin 1 => U) 0

theorem exists_scalarSobolevReaction_quadratic_bound
    (hk : (n : ℝ) < 2 * (k : ℝ)) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : f 0 = 0) (r : ℝ) (hd : HasDerivAt f r 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : WholeHk n k, ‖U‖ ≤ 1 →
      ‖scalarSobolevReaction hk f hf hf0 U - r • U‖ ≤ C * ‖U‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_finiteComposition_remainder_bound hk
    (scalarReactionFamily_contDiff f hf) hf0 (0 : Fin 1 → WholeHk n k)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro U hU
  have hb := hC (fun _ : Fin 1 => U) (by rwa [norm_singleton_family])
  have hz : finiteComposition hk (scalarReactionFamily_contDiff f hf) hf0
      (0 : Fin 1 → WholeHk n k) = 0 := by
    exact scalarSobolevReaction_zero hk f hf hf0
  rw [zero_add, hz, sub_zero, scalarSobolevReaction_derivative_zero hk f hf r hd U,
    norm_singleton_family] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg ‖U‖))


end

end WeightedCalderon.Nonlinear
