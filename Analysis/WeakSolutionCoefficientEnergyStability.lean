module

public import CoefficientEnergyComparison
public import WeakDirichletWellposed

/-! Actual all-p coefficient perturbation bound for weak Dirichlet solutions.
The ORIGINAL two nonlinear weak equations and their true common trace give
global minimality and a quantitative integrated Bregman error. Constants are
chosen from coefficient bands before the unknown solution; no desired
continuous-dependence or solution-gradient bound is supplied.
Reuse: the independently checked actual weak energy/minimizer/trace theorems
and Mathlib integral/order algebra. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {n : ℕ} [NeZero n]

theorem weakSolutions_coefficient_bregman_bound
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {γ κ u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hv : IsWeakSolution Ω p κ v h)
    (htrace : SameTrace Ω p v u h g)
    (c C δ : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hsmall : δ ≤ c/2)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hκm : AEStronglyMeasurable κ (domainMeasure Ω))
    (hγband : ∀ᵐ x ∂domainMeasure Ω,c ≤ γ x ∧ γ x ≤ C)
    (hclose : ∀ᵐ x ∂domainMeasure Ω,|κ x-γ x| ≤ δ) :
    Integrable (fun x => WeightedCalderon.bregmanGap p (γ x) (h x) (g x))
      (domainMeasure Ω) ∧
    0 ≤ (∫ x, WeightedCalderon.bregmanGap p (γ x) (h x) (g x) ∂domainMeasure Ω) ∧
    (∫ x, WeightedCalderon.bregmanGap p (γ x) (h x) (g x) ∂domainMeasure Ω) ≤
      δ*(1+2*(C+δ)/c)*energy Ω p (fun _ => 1) g := by
  letI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.one_le_ofReal.mpr hu.1.le⟩
  have hp : 1 < p := hu.1
  have hc2 : 0 < c/2 := div_pos hc (by norm_num)
  have hγb : ∀ᵐ x ∂domainMeasure Ω,|γ x| ≤ C := by
    filter_upwards [hγband] with x hx
    simpa only [abs_of_pos (lt_of_lt_of_le hc hx.1)] using hx.2
  have hκband : ∀ᵐ x ∂domainMeasure Ω,c/2 ≤ κ x ∧ κ x ≤ C+δ := by
    filter_upwards [hγband,hclose] with x hx hd
    have hab := abs_le.mp hd
    constructor <;> linarith [hx.1,hx.2,hab.1,hab.2]
  have hκb : ∀ᵐ x ∂domainMeasure Ω,|κ x| ≤ C+δ := by
    filter_upwards [hκband] with x hx
    simpa only [abs_of_pos (lt_of_lt_of_le hc2 hx.1)] using hx.2
  have hγpos : ∀ᵐ x ∂domainMeasure Ω,0 < γ x :=
    hγband.mono (fun _ hx => lt_of_lt_of_le hc hx.1)
  have hκpos : ∀ᵐ x ∂domainMeasure Ω,0 < κ x :=
    hκband.mono (fun _ hx => lt_of_lt_of_le hc2 hx.1)
  have htrace' : SameTrace Ω p u v g h :=
    sameTrace_of_same_extension hp hu.2.1 hv.2.1 hu.2.1
      (sameTrace_refl Ω p u g) htrace
  have hminκ := (weakSolution_energy_minimal (C := C+δ)
    hv hu.2.1 htrace' hκm hκb hκpos).1
  obtain ⟨hiB,hB⟩ := weakSolution_integral_bregman
    (C := C) hu hv.2.1 htrace hγm hγb
  have hBnon : 0 ≤ (∫ x, WeightedCalderon.bregmanGap p (γ x) (h x) (g x)
      ∂domainMeasure Ω) := by
    apply integral_nonneg_of_ae
    filter_upwards [hγpos] with x hx
    exact WeightedCalderon.bregmanGap_nonneg p (γ x) hp hx (h x) (g x)
  have hLower : (c/2)*energy Ω p (fun _ => 1) h ≤ energy Ω p κ h := by
    rw [← energy_constant_weight Ω p (c/2) h]
    apply energy_mono_coefficients Ω p hp (fun _ => c/2) κ (c/2) (C+δ) h
      aestronglyMeasurable_const hκm
      (by simp only [abs_of_pos hc2,le_refl,eventually_true])
      hκb hv.2.1.gradient_memLp
    exact hκband.mono (fun _ hx => hx.1)
  have hUpper : energy Ω p κ g ≤ (C+δ)*energy Ω p (fun _ => 1) g := by
    rw [← energy_constant_weight Ω p (C+δ) g]
    apply energy_mono_coefficients Ω p hp κ (fun _ => C+δ) (C+δ) (C+δ) g
      hκm aestronglyMeasurable_const hκb
      (by simp only [abs_of_nonneg (add_nonneg hC hδ),le_refl,eventually_true])
      hu.2.1.gradient_memLp
    exact hκband.mono (fun _ hx => hx.2)
  have hEh : energy Ω p (fun _ => 1) h ≤
      (2*(C+δ)/c)*energy Ω p (fun _ => 1) g := by
    have hchain := hLower.trans (hminκ.trans hUpper)
    calc
      _ ≤ ((C+δ)*energy Ω p (fun _ => 1) g)/(c/2) :=
        (le_div_iff₀ hc2).mpr (by nlinarith only [hchain])
      _ = _ := by field_simp
  have hclose' : ∀ᵐ x ∂domainMeasure Ω,|γ x-κ x| ≤ δ := by
    filter_upwards [hclose] with x hx
    rwa [abs_sub_comm]
  have hDiffh := energy_abs_sub_coefficients_le Ω p hp γ κ C (C+δ) δ hδ h
    hγm hκm hγb hκb hv.2.1.gradient_memLp hclose'
  have hDiffg := energy_abs_sub_coefficients_le Ω p hp γ κ C (C+δ) δ hδ g
    hγm hκm hγb hκb hu.2.1.gradient_memLp hclose'
  have hD1 : energy Ω p γ h-energy Ω p κ h ≤
      δ*energy Ω p (fun _ => 1) h := (le_abs_self _).trans hDiffh
  have hD0 : energy Ω p κ g-energy Ω p γ g ≤
      δ*energy Ω p (fun _ => 1) g := by
    have hz := (neg_le_abs (energy Ω p γ g-energy Ω p κ g)).trans hDiffg
    linarith only [hz]
  refine ⟨hiB,hBnon,?_⟩
  calc
    _ = energy Ω p γ h-energy Ω p γ g := hB
    _ ≤ δ*(energy Ω p (fun _ => 1) h+energy Ω p (fun _ => 1) g) := by
      linarith only [hminκ,hD1,hD0]
    _ ≤ δ*((2*(C+δ)/c)*energy Ω p (fun _ => 1) g+
        energy Ω p (fun _ => 1) g) :=
      mul_le_mul_of_nonneg_left (by linarith only [hEh]) hδ
    _ = _ := by ring

end WeightedCalderon.WeakProblem
end
