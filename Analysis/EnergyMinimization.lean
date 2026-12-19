module

public import WeakDirichletUniqueness
public import BregmanBounds

/-!
# Actual weak solutions minimise the weighted p-energy

The gradients, Sobolev membership, zero-trace closure and integrals are the
actual objects in `WeakProblem`. The supporting-plane and strict Bregman
inequalities are proved in `BregmanBounds`, including critical gradients.
Integrating the exact remainder and testing the actual weak equation gives
global energy minimality and its equality case, for every real p>1.

The final smooth-weight corollaries derive integrability and coefficient
bounds from the manuscript's domain and weight conditions. Forward existence
and geometric fractional boundary-trace identification remain distinct
obligations; neither is an assumed structure field in this module.

Author: Codex AI. This is newly authored proof
work, requiring independent review by a different reviewer.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

/-- The weak scalar density is the genuine inner product with the actual
nonlinear vector flux. -/
theorem fluxPairDensity_eq_inner_flux {n : ℕ} (p : ℝ) (γ : Space n → ℝ)
    (g h : Space n → Space n) (x : Space n) :
    fluxPairDensity p γ g h x = ⟪h x, WeightedCalderon.flux p (γ x) (g x)⟫_ℝ := by
  simp only [fluxPairDensity, WeightedCalderon.flux, inner_smul_right]
  rw [real_inner_comm (g x) (h x)]

/-- The actual integral definition of energy agrees with the pointwise
energy density used in the global convexity proof. -/
theorem energy_eq_integral_energyDensity {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) (γ : Space n → ℝ)
    (g : Space n → Space n) :
    energy Ω p γ g =
      ∫ x, WeightedCalderon.energyDensity p (γ x) (g x) ∂domainMeasure Ω := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    unfold WeightedCalderon.energyDensity
    ring)

/-- Genuine integrability of the normalised pointwise energy from the
actual Lp gradient and a bounded measurable coefficient. -/
theorem normalizedEnergyDensity_integrable {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (g : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω)) :
    Integrable (fun x => WeightedCalderon.energyDensity p (γ x) (g x))
      (domainMeasure Ω) := by
  apply ((energyDensity_integrable Ω p C hp γ g hγm hγb hg).const_mul (1 / p)).congr
  exact Filter.Eventually.of_forall (fun x => by
    simp only [WeightedCalderon.energyDensity]
    ring)

/-- The exact integrated Bregman remainder is the energy difference for a
competitor with the same actual quotient trace. Integrability is established
from the actual Sobolev gradients, not postulated for the conclusion. -/
theorem weakSolution_integral_bregman {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p C : ℝ}
    {γ u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hv : MemW1p Ω p v h)
    (htrace : SameTrace Ω p v u h g)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C) :
    Integrable (fun x => WeightedCalderon.bregmanGap p (γ x) (h x) (g x))
      (domainMeasure Ω) ∧
    (∫ x, WeightedCalderon.bregmanGap p (γ x) (h x) (g x) ∂domainMeasure Ω) =
      energy Ω p γ h - energy Ω p γ g := by
  have hiu := normalizedEnergyDensity_integrable Ω p C hu.1 γ g
    hγm hγb hu.2.1.gradient_memLp
  have hiv := normalizedEnergyDensity_integrable Ω p C hu.1 γ h
    hγm hγb hv.gradient_memLp
  have hisub : Integrable (fun x => WeightedCalderon.energyDensity p (γ x) (h x) -
      WeightedCalderon.energyDensity p (γ x) (g x)) (domainMeasure Ω) := by
    apply (hiv.sub hiu).congr
    exact Filter.Eventually.of_forall (fun x => by simp only [Pi.sub_apply])
  obtain ⟨hit, hzt⟩ := hu.2.2 (fun x => v x - u x) (fun x => h x - g x)
    (hv.sub hu.2.1) htrace
  have hformula : (fun x => WeightedCalderon.bregmanGap p (γ x) (h x) (g x)) =
      fun x => WeightedCalderon.energyDensity p (γ x) (h x) -
        WeightedCalderon.energyDensity p (γ x) (g x) -
          fluxPairDensity p γ g (fun y => h y - g y) x := by
    funext x
    rw [WeightedCalderon.bregmanGap, fluxPairDensity_eq_inner_flux]
  constructor
  · rw [hformula]
    exact (hiv.sub hiu).sub hit
  · rw [hformula, integral_sub hisub hit, integral_sub hiv hiu, hzt, sub_zero,
      energy_eq_integral_energyDensity, energy_eq_integral_energyDensity]

/-- Every actual weak solution is a global energy minimiser among all
actual W^{1,p} competitors of the same quotient trace. Equality occurs
exactly when the weak gradients agree a.e.; critical vectors are included. -/
theorem weakSolution_energy_minimal {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p C : ℝ}
    {γ u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hv : MemW1p Ω p v h)
    (htrace : SameTrace Ω p v u h g)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hγp : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x) :
    energy Ω p γ g ≤ energy Ω p γ h ∧
      (energy Ω p γ h = energy Ω p γ g ↔ h =ᵐ[domainMeasure Ω] g) := by
  obtain ⟨hiB, hB⟩ := weakSolution_integral_bregman hu hv htrace hγm hγb
  have hnB : 0 ≤ᵐ[domainMeasure Ω]
      (fun x => WeightedCalderon.bregmanGap p (γ x) (h x) (g x)) := by
    filter_upwards [hγp] with x hx
    exact WeightedCalderon.bregmanGap_nonneg p (γ x) hu.1 hx (h x) (g x)
  constructor
  · have := integral_nonneg_of_ae hnB
    rw [hB] at this
    exact sub_nonneg.mp this
  · constructor
    · intro he
      have hzero : (∫ x, WeightedCalderon.bregmanGap p (γ x) (h x) (g x)
          ∂domainMeasure Ω) = 0 := by rw [hB, he, sub_self]
      have haez := (integral_eq_zero_iff_of_nonneg_ae hnB hiB).mp hzero
      filter_upwards [hγp, haez] with x hx hz
      by_contra hne
      exact (ne_of_gt (WeightedCalderon.bregmanGap_pos p (γ x) hu.1 hx
        (h x) (g x) hne)) hz
    · intro he
      unfold energy
      congr 1
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]

/-- Global energy minimality under the paper's actual smooth positive
weight and bounded smooth domain assumptions, with no additional bound or
measurability condition left as a premise. -/
theorem weakSolution_energy_minimal_of_smoothWeight {n : ℕ}
    (D : SmoothBoundedDomain n) {p : ℝ} {γ u v : Space n → ℝ}
    {g h : Space n → Space n} (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g) (hv : MemW1p D.carrier p v h)
    (htrace : SameTrace D.carrier p v u h g) :
    energy D.carrier p γ g ≤ energy D.carrier p γ h ∧
      (energy D.carrier p γ h = energy D.carrier p γ g ↔
        h =ᵐ[domainMeasure D.carrier] g) := by
  obtain ⟨C, hC, hbound⟩ := SmoothPositiveWeight.bounded_on_closure D hγ
  apply weakSolution_energy_minimal (C := C) hu hv htrace hγ.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hbound x (subset_closure hx)
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hγ.2 x (subset_closure hx)

/-- The actual weak solution is the unique global energy minimiser in its
quotient-trace class, up to a.e. equality of values and weak gradients.
The Poincare consequence is proved in `PoincareLp` for every real p>1. -/
theorem weakSolution_unique_energy_minimizer {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u v : Space n → ℝ} {g h : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g) (hv : MemW1p D.carrier p v h)
    (htrace : SameTrace D.carrier p v u h g) :
    energy D.carrier p γ g ≤ energy D.carrier p γ h ∧
      (energy D.carrier p γ h = energy D.carrier p γ g ↔
        v =ᵐ[domainMeasure D.carrier] u ∧ h =ᵐ[domainMeasure D.carrier] g) := by
  obtain ⟨hmin, heq⟩ := weakSolution_energy_minimal_of_smoothWeight D hγ hu hv htrace
  refine ⟨hmin, ?_⟩
  constructor
  · intro he
    have hg := heq.mp he
    have hdiff : (fun x => h x - g x) =ᵐ[domainMeasure D.carrier] 0 := by
      filter_upwards [hg] with x hx
      simp [hx]
    have hvu := hasZeroTrace_eq_zero_of_gradient_zero D hn p hu.1 htrace hdiff
    refine ⟨?_, hg⟩
    filter_upwards [hvu] with x hx
    exact sub_eq_zero.mp hx
  · intro he
    exact heq.mpr he.2

end WeightedCalderon.WeakProblem

end
