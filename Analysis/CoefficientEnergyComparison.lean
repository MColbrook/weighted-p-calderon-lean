module

public import EnergyMinimization
import Mathlib.Tactic

/-! Actual weighted p-energy dependence on bounded measurable coefficients.
The norms and integrals are the original physical restricted-volume objects.
Integrability is derived from actual Lp membership, not assumed for a desired
comparison. These all-p estimates will be used with genuine weak minimizers.
Reuse: the independently checked actual EnergyMinimization and Mathlib Bochner
integral/order lemmas. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n : ℕ}

theorem energy_constant_weight
    (Ω : TopologicalSpace.Opens (Space n)) (p t : ℝ) (g : Space n → Space n) :
    energy Ω p (fun _ => t) g = t * energy Ω p (fun _ => 1) g := by
  simp only [energy,one_mul,integral_const_mul]
  ring

theorem energy_nonnegative_of_weight_nonnegative
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (g : Space n → Space n)
    (hγ : ∀ᵐ x ∂domainMeasure Ω,0 ≤ γ x) :
    0 ≤ energy Ω p γ g := by
  unfold energy
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [hγ] with x hx
  exact mul_nonneg hx (Real.rpow_nonneg (norm_nonneg _) _)

theorem energy_mono_coefficients
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) (hp : 1 < p)
    (γ κ : Space n → ℝ) (Cγ Cκ : ℝ) (g : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hκm : AEStronglyMeasurable κ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω,|γ x| ≤ Cγ)
    (hκb : ∀ᵐ x ∂domainMeasure Ω,|κ x| ≤ Cκ)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (horder : ∀ᵐ x ∂domainMeasure Ω,γ x ≤ κ x) :
    energy Ω p γ g ≤ energy Ω p κ g := by
  rw [energy_eq_integral_energyDensity,energy_eq_integral_energyDensity]
  apply integral_mono_ae
    (normalizedEnergyDensity_integrable Ω p Cγ hp γ g hγm hγb hg)
    (normalizedEnergyDensity_integrable Ω p Cκ hp κ g hκm hκb hg)
  filter_upwards [horder] with x hx
  unfold WeightedCalderon.energyDensity
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hx (by linarith : 0 ≤ p))
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem energy_abs_sub_coefficients_le
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ) (hp : 1 < p)
    (γ κ : Space n → ℝ) (Cγ Cκ δ : ℝ) (hδ : 0 ≤ δ)
    (g : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hκm : AEStronglyMeasurable κ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω,|γ x| ≤ Cγ)
    (hκb : ∀ᵐ x ∂domainMeasure Ω,|κ x| ≤ Cκ)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hclose : ∀ᵐ x ∂domainMeasure Ω,|γ x-κ x| ≤ δ) :
    |energy Ω p γ g-energy Ω p κ g| ≤
      δ * energy Ω p (fun _ => 1) g := by
  have hiγ := normalizedEnergyDensity_integrable Ω p Cγ hp γ g hγm hγb hg
  have hiκ := normalizedEnergyDensity_integrable Ω p Cκ hp κ g hκm hκb hg
  have hi1 := normalizedEnergyDensity_integrable Ω p 1 hp
    (fun _ => 1) g aestronglyMeasurable_const (by simp) hg
  have hpoint : ∀ᵐ x ∂domainMeasure Ω,
      |WeightedCalderon.energyDensity p (γ x) (g x)-
        WeightedCalderon.energyDensity p (κ x) (g x)| ≤
        δ * WeightedCalderon.energyDensity p 1 (g x) := by
    filter_upwards [hclose] with x hx
    have hn : 0 ≤ WeightedCalderon.energyDensity p 1 (g x) := by
      unfold WeightedCalderon.energyDensity
      positivity
    have heq : WeightedCalderon.energyDensity p (γ x) (g x)-
        WeightedCalderon.energyDensity p (κ x) (g x) =
        (γ x-κ x)*WeightedCalderon.energyDensity p 1 (g x) := by
      unfold WeightedCalderon.energyDensity
      ring
    rw [heq,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right hx hn
  calc
    _ = |∫ x, (WeightedCalderon.energyDensity p (γ x) (g x)-
        WeightedCalderon.energyDensity p (κ x) (g x)) ∂domainMeasure Ω| := by
      rw [energy_eq_integral_energyDensity,energy_eq_integral_energyDensity,
        integral_sub hiγ hiκ]
    _ ≤ ∫ x, |WeightedCalderon.energyDensity p (γ x) (g x)-
        WeightedCalderon.energyDensity p (κ x) (g x)| ∂domainMeasure Ω := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := domainMeasure Ω)
          (fun x => WeightedCalderon.energyDensity p (γ x) (g x)-
            WeightedCalderon.energyDensity p (κ x) (g x))
    _ ≤ ∫ x, δ*WeightedCalderon.energyDensity p 1 (g x) ∂domainMeasure Ω :=
      integral_mono_ae (hiγ.sub hiκ).abs (hi1.const_mul δ) hpoint
    _ = _ := by
      rw [integral_const_mul,← energy_eq_integral_energyDensity]

end WeightedCalderon.WeakProblem
end
