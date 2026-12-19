module

public import WeakSolutionCoefficientEnergyStability
public import WeightedMeasure

/-! A genuine coefficient neighborhood of an ACTUAL weak Dirichlet background.
The original smooth positive weight constructs the positive coefficient bands.
One radius and error constant are chosen BEFORE every nearby measurable weight
and every perturbed solution. Nearby actual weak solutions are CONSTRUCTED;
EVERY solution with the true common trace has the quantitative Bregman bound.
This is all-p energy dependence, not a C1/Schauder/IFT conclusion.
Author: Codex AI. Actual weak existence/minimality and
pinned Mathlib compactness/order proofs retain their prior attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {n : ℕ}

theorem exists_actual_weight_neighborhood_with_bregman_control
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u : Space n → ℝ} {g : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g) :
    ∃ r K : ℝ,0 < r ∧ 0 < K ∧
      ∀ (κ : Space n → ℝ),
      AEStronglyMeasurable κ (domainMeasure D.carrier) →
      ∀ δ : ℝ,0 ≤ δ → δ ≤ r →
      (∀ᵐ x ∂domainMeasure D.carrier,|κ x-γ x| ≤ δ) →
      (∃ (v : Space n → ℝ) (h : Space n → Space n),
        IsWeakSolution D.carrier p κ v h ∧ SameTrace D.carrier p v u h g) ∧
      ∀ (v : Space n → ℝ) (h : Space n → Space n),
        IsWeakSolution D.carrier p κ v h →
        SameTrace D.carrier p v u h g →
        Integrable (fun x => WeightedCalderon.bregmanGap p (γ x) (h x) (g x))
          (domainMeasure D.carrier) ∧
        0 ≤ (∫ x, WeightedCalderon.bregmanGap p (γ x) (h x) (g x)
          ∂domainMeasure D.carrier) ∧
        (∫ x, WeightedCalderon.bregmanGap p (γ x) (h x) (g x)
          ∂domainMeasure D.carrier) ≤ δ*K := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨c,hc,hfloor⟩ := hγ.lower_bound_on_closure D
  obtain ⟨C,hC,hupper⟩ := hγ.bounded_on_closure D
  let r : ℝ := c/2
  have hr : 0 < r := div_pos hc (by norm_num)
  let E0 : ℝ := energy D.carrier p (fun _ => 1) g
  have hE0 : 0 ≤ E0 :=
    energy_nonnegative_of_weight_nonnegative D.carrier p hu.1
      (fun _ => 1) g (by simp)
  let M : ℝ := 1+2*(C+r)/c
  have hM : 0 ≤ M := by dsimp only [M];positivity
  let K : ℝ := 1+M*E0
  have hK : 0 < K := by dsimp only [K];positivity
  have hγband : ∀ᵐ x ∂domainMeasure D.carrier,c ≤ γ x ∧ γ x ≤ C := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact ⟨hfloor x (subset_closure hx),
      (le_abs_self _).trans (hupper x (subset_closure hx))⟩
  refine ⟨r,K,hr,hK,?_⟩
  intro κ hκm δ hδ hδr hclose
  have hsmall : δ ≤ c/2 := hδr
  have hκband : ∀ᵐ x ∂domainMeasure D.carrier,c/2 ≤ κ x ∧ κ x ≤ C+δ := by
    filter_upwards [hγband,hclose] with x hx hd
    have hab := abs_le.mp hd
    constructor <;> linarith [hx.1,hx.2,hab.1,hab.2]
  obtain ⟨v,h,hv,htrace⟩ := exists_weakDirichlet_of_boundedWeight D hn p hu.1
    κ (C+δ) (c/2) hr (hκband.mono (fun _ hx => hx.2))
    (hκband.mono (fun _ hx => hx.1)) hκm u g hu.2.1
  refine ⟨⟨v,h,hv,htrace⟩,?_⟩
  intro v h hv htrace
  obtain ⟨hiB,hnon,hbound⟩ := weakSolutions_coefficient_bregman_bound
    hu hv htrace c C δ hc hC hδ hsmall hγ.aestronglyMeasurable hκm hγband hclose
  have hfactor : 1+2*(C+δ)/c ≤ M := by
    have hh := div_le_div_of_nonneg_right
      (show 2*(C+δ) ≤ 2*(C+r) by linarith only [hδr]) hc.le
    dsimp only [M]
    linarith only [hh]
  have hKbound : (1+2*(C+δ)/c)*E0 ≤ K := by
    have hh := mul_le_mul_of_nonneg_right hfactor hE0
    dsimp only [K]
    linarith only [hh]
  refine ⟨hiB,hnon,?_⟩
  calc
    _ ≤ δ*(1+2*(C+δ)/c)*E0 := hbound
    _ = δ*((1+2*(C+δ)/c)*E0) := by ring
    _ ≤ δ*K := mul_le_mul_of_nonneg_left hKbound hδ

end WeightedCalderon.WeakProblem
end
