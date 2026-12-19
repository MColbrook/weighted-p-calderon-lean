module

public import IntegralSecondVariation
public import EnergyMinimization
public import EnergyFirstVariation

/-!
# Actual energy remainders for fixed Sobolev competitors

The energy and nonlinear flux pairing are the actual integrals in
`WeakProblem`. Integrability and the exact density identity are proved
before applying the fixed-competitor limits. No PDE solution-map derivative
is assumed. Source: `eq:exact-second-remainder` and the following
fixed-competitor limits in `weighted_p_calderon.tex`.
-/

@[expose] public section

namespace WeightedCalderon.WeakProblem

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

noncomputable section

def secondEnergyRemainder {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (p : ℝ) (γ : Space n → ℝ) (g h : Space n → Space n) (t : ℝ) : ℝ :=
  (2 / t ^ 2) * (energy Ω p γ (fun x => g x + t • h x) - energy Ω p γ g -
    t * dnPairing Ω p γ g h)

/-- The first-order term is the actual energy derivative in this direction. -/
theorem secondEnergyRemainder_eq_deriv {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγnonneg : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ γ x)
    (hγb : ∀ᵐ x ∂domainMeasure Ω, γ x ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω)) (t : ℝ) :
    secondEnergyRemainder Ω p γ g h t = (2 / t ^ 2) *
      (energy Ω p γ (fun x => g x + t • h x) - energy Ω p γ g -
        t * deriv (fun s : ℝ => energy Ω p γ (fun x => g x + s • h x)) 0) := by
  rw [(hasDerivAt_energy_line_zero Ω p C hp γ g h hγm hγnonneg hγb hg hh).deriv]
  rfl

/-- Exact integral representation with all integrability proved from the
actual Lp gradients and bounded measurable coefficient. -/
theorem secondEnergyRemainder_eq_integral {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 1 < p) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω)) (t : ℝ) :
    Integrable (fun x => secondRemainder p (γ x) t (g x) (h x)) (domainMeasure Ω) ∧
      secondEnergyRemainder Ω p γ g h t =
        ∫ x, secondRemainder p (γ x) t (g x) (h x) ∂domainMeasure Ω := by
  have hsum : MemLp (fun x => g x + t • h x) (ENNReal.ofReal p) (domainMeasure Ω) := by
    have hpoint : g + t • h = (fun x => g x + t • h x) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply]
    rw [← hpoint]
    exact hg.add (hh.const_smul t)
  have hisum := normalizedEnergyDensity_integrable Ω p C hp γ (fun x => g x + t • h x) hγm hγb hsum
  have hig := normalizedEnergyDensity_integrable Ω p C hp γ g hγm hγb hg
  have hipair := fluxPairDensity_integrable Ω p C hp hC γ g h hγm hγb hg hh
  have hidiff : Integrable (fun x => energyDensity p (γ x) (g x + t • h x) -
      energyDensity p (γ x) (g x)) (domainMeasure Ω) := by
    apply (hisum.sub hig).congr
    exact Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]
  have hformula : (fun x => secondRemainder p (γ x) t (g x) (h x)) =
      fun x => (2 / t ^ 2) * (energyDensity p (γ x) (g x + t • h x) -
        energyDensity p (γ x) (g x) - t * fluxPairDensity p γ g h x) := by
    funext x
    rw [secondRemainder, fluxPairDensity_eq_inner_flux]
  constructor
  · rw [hformula]
    apply ((hidiff.sub (hipair.const_mul t)).const_mul (2 / t ^ 2)).congr
    exact Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]
  · rw [hformula, integral_const_mul, integral_sub hidiff (hipair.const_mul t),
      integral_sub hisum hig, integral_const_mul]
    rw [secondEnergyRemainder, energy_eq_integral_energyDensity,
      energy_eq_integral_energyDensity]
    rfl

theorem tendsto_secondEnergyRemainder_superquadratic {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hγpos : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω)) :
    Tendsto (secondEnergyRemainder Ω p γ g h) (𝓝[≠] 0)
      (𝓝 (∫ x, ⟪h x, fluxDerivative p (γ x) (g x) (h x)⟫_ℝ ∂domainMeasure Ω)) := by
  have heq : secondEnergyRemainder Ω p γ g h =
      fun t => ∫ x, secondRemainder p (γ x) t (g x) (h x) ∂domainMeasure Ω := by
    funext t
    exact (secondEnergyRemainder_eq_integral Ω p C (by linarith) hC γ g h hγm hγb hg hh t).2
  rw [heq]
  exact tendsto_integral_secondRemainder_superquadratic p C hp hC γ g h hγm hγpos hγb hg hh

theorem tendsto_secondEnergyRemainder_singular {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 1 < p) (hp2 : p < 2) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hγpos : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω))
    (hcritical : ∀ᵐ x ∂domainMeasure Ω, g x = 0 → h x = 0)
    (hquadratic : Integrable (fun x => ⟪h x, fluxDerivative p (γ x) (g x) (h x)⟫_ℝ)
      (domainMeasure Ω)) :
    Tendsto (secondEnergyRemainder Ω p γ g h) (𝓝[≠] 0)
      (𝓝 (∫ x, ⟪h x, fluxDerivative p (γ x) (g x) (h x)⟫_ℝ ∂domainMeasure Ω)) := by
  have heq : secondEnergyRemainder Ω p γ g h =
      fun t => ∫ x, secondRemainder p (γ x) t (g x) (h x) ∂domainMeasure Ω := by
    funext t
    exact (secondEnergyRemainder_eq_integral Ω p C hp hC γ g h hγm hγb hg hh t).2
  rw [heq]
  exact tendsto_integral_secondRemainder_singular_of_quadratic p hp hp2 γ g h hγm
    hg.aestronglyMeasurable hh.aestronglyMeasurable hγpos hcritical hquadratic

/-- The same remainder written before taking the gradient quotient. -/
def shiftedSecondEnergyGap {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (p : ℝ) (γ : Space n → ℝ) (g G : Space n → Space n) (t : ℝ) : ℝ :=
  (2 / t ^ 2) * (energy Ω p γ G - energy Ω p γ g -
    (dnPairing Ω p γ g G - dnPairing Ω p γ g g))

/-- Actual weak solutions minimise the exact energy remainder in their
quotient-trace class. The linear term is constant on that class by the
base solution's actual weak equation. -/
theorem shiftedSecondEnergyGap_minimal {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p C : ℝ} {γ u U V : Space n → ℝ}
    {g G H : Space n → Space n} (hu : IsWeakSolution Ω p γ u g)
    (hU : IsWeakSolution Ω p γ U G) (hV : MemW1p Ω p V H)
    (htrace : SameTrace Ω p V U H G) (hC : 0 ≤ C)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hγpos : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x) (t : ℝ) :
    shiftedSecondEnergyGap Ω p γ g G t ≤ shiftedSecondEnergyGap Ω p γ g H t := by
  have he := (weakSolution_energy_minimal hU hV htrace hγm hγb hγpos).1
  have hd := dnPairing_extension_independent_of_boundedWeight hu hV hU.2.1 htrace hC hγm hγb
  unfold shiftedSecondEnergyGap
  rw [← hd]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (sub_le_sub_right he (energy Ω p γ g))
      (dnPairing Ω p γ g H - dnPairing Ω p γ g g))
    (div_nonneg (by norm_num) (sq_nonneg t))

theorem shiftedSecondEnergyGap_eq_secondEnergyRemainder {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 1 < p) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω)) (t : ℝ) :
    shiftedSecondEnergyGap Ω p γ g (fun x => g x + t • h x) t =
      secondEnergyRemainder Ω p γ g h t := by
  have hig := fluxPairDensity_integrable Ω p C hp hC γ g g hγm hγb hg hg
  have hih := fluxPairDensity_integrable Ω p C hp hC γ g h hγm hγb hg hh
  have hscale : fluxPairDensity p γ g (fun x => t • h x) =
      fun x => t * fluxPairDensity p γ g h x := by
    funext x
    simp only [fluxPairDensity, inner_smul_right]
    ring
  have hit : Integrable (fluxPairDensity p γ g (fun x => t • h x)) (domainMeasure Ω) := by
    rw [hscale]
    exact hih.const_mul t
  have hdn := dnPairing_add Ω p γ g g (fun x => t • h x) hig hit
  rw [dnPairing_smul] at hdn
  unfold shiftedSecondEnergyGap secondEnergyRemainder
  rw [hdn]
  congr 1
  ring

/-- The manuscript's minimisation claim for `q_t`, derived from actual weak
solutions and their actual perturbed quotient-trace class. Lp membership
of the quotient gradients follows from those solutions and `t≠0`. -/
theorem secondEnergyRemainder_minimal {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p C t : ℝ} {γ u U V : Space n → ℝ}
    {g h k : Space n → Space n} (hu : IsWeakSolution Ω p γ u g)
    (hU : IsWeakSolution Ω p γ U (fun x => g x + t • h x))
    (hV : MemW1p Ω p V (fun x => g x + t • k x))
    (htrace : SameTrace Ω p V U (fun x => g x + t • k x) (fun x => g x + t • h x))
    (ht : t ≠ 0) (hC : 0 ≤ C)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hγpos : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x) :
    secondEnergyRemainder Ω p γ g h t ≤ secondEnergyRemainder Ω p γ g k t := by
  have hquotient (w : Space n → Space n)
      (hw : MemLp (fun x => g x + t • w x) (ENNReal.ofReal p) (domainMeasure Ω)) :
      MemLp w (ENNReal.ofReal p) (domainMeasure Ω) := by
    have hmem := (hw.sub hu.2.1.gradient_memLp).const_smul t⁻¹
    have heq : t⁻¹ • ((fun x => g x + t • w x) - g) = w := by
      funext x
      simp only [Pi.smul_apply, Pi.sub_apply, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ ht, one_smul]
    rw [heq] at hmem
    exact hmem
  have hh := hquotient h hU.2.1.gradient_memLp
  have hk := hquotient k hV.gradient_memLp
  have hmin := shiftedSecondEnergyGap_minimal hu hU hV htrace hC hγm hγb hγpos t
  rw [shiftedSecondEnergyGap_eq_secondEnergyRemainder Ω p C hu.1 hC γ g h hγm hγb hu.2.1.gradient_memLp hh,
    shiftedSecondEnergyGap_eq_secondEnergyRemainder Ω p C hu.1 hC γ g k hγm hγb hu.2.1.gradient_memLp hk] at hmin
  exact hmin

end

end WeightedCalderon.WeakProblem
