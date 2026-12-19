module

public import ReducedBoundaryEnergy

/-!
# Actual superquadratic weak-solution families from the source hypotheses

Forward existence constructs every perturbed solution in the actual affine
trace class. Smooth positivity on the compact closure supplies all bounds
and measurability used by the proved two-sided boundary-energy limit.
Neither a solution family nor a uniform perturbed-gradient bound is a
new source assumption.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem smoothWeight_positive_ae_for_variation (D : SmoothBoundedDomain (m + 1))
    {γ : Space (m + 1) → ℝ} (hγ : SmoothPositiveWeight D.carrier γ) :
    ∀ᵐ x ∂domainMeasure D.carrier, 0 < γ x := by
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact hγ.2 x (subset_closure hx)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem exists_affine_trace_weak_solution_family
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 1 < p)
    (γ : Space (m + 1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    {u H : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hu : IsWeakSolution D.carrier p γ u g) (hH : MemW1p D.carrier p H h) :
    ∃ (U : ℝ → Space (m + 1) → ℝ) (G : ℝ → Space (m + 1) → Space (m + 1)),
      ∀ t, IsWeakSolution D.carrier p γ (U t) (G t) ∧
        SameTrace D.carrier p (U t) (fun x => u x + t * H x) (G t) (fun x => g x + t • h x) := by
  classical
  have hex (t : ℝ) : ∃ (U : Space (m + 1) → ℝ) (G : Space (m + 1) → Space (m + 1)),
      IsWeakSolution D.carrier p γ U G ∧
        SameTrace D.carrier p U (fun x => u x + t * H x) G (fun x => g x + t • h x) :=
    exists_weakDirichlet_of_smoothWeight D hn p hp γ hγ _ _ (hu.2.1.add (scale_memW1p t hH))
  let U : ℝ → Space (m + 1) → ℝ := fun t => (hex t).choose
  let G : ℝ → Space (m + 1) → Space (m + 1) := fun t => (hex t).choose_spec.choose
  exact ⟨U, G, fun t => (hex t).choose_spec.choose_spec⟩

/-- Full actual superquadratic two-sided energy variation for an actual
forward-generated affine-trace family under the manuscript's domain and
smooth-positive-weight hypotheses. Every auxiliary bound is derived. -/
theorem exists_boundaryEnergyRemainder_limit_of_smoothWeight
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 2 < p)
    (γ : Space (m + 1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    {u H : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hu : IsWeakSolution D.carrier p γ u g) (hH : MemW1p D.carrier p H h) :
    ∃ (C : ℝ) (hC : 0 ≤ C) (hupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
      (U : ℝ → Space (m + 1) → ℝ) (G : ℝ → Space (m + 1) → Space (m + 1)),
      (∀ t, IsWeakSolution D.carrier p γ (U t) (G t) ∧
        SameTrace D.carrier p (U t) (fun x => u x + t * H x) (G t) (fun x => g x + t • h x)) ∧
      Tendsto (fun t => boundaryEnergyRemainder (Ω := D.carrier) (p := p) γ g (G t) h t)
        (𝓝[≠] 0) (𝓝 (‖WeightedCompletion.affineMinimizerMap C hp hC γ g hγ.aestronglyMeasurable
          ((smoothWeight_positive_ae_for_variation D hγ).mono (fun _ hx => hx.le)) hupper
            hu.2.1.gradient_memLp (hH.gradient_memLp.toLp h)‖ ^ 2)) := by
  let _ : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  obtain ⟨C, hC, hbound⟩ := SmoothPositiveWeight.bounded_on_closure D hγ
  have hupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (le_abs_self (γ x)).trans (hbound x (subset_closure hx))
  obtain ⟨U, G, hfamily⟩ := exists_affine_trace_weak_solution_family D hn (by linarith) γ hγ hu hH
  refine ⟨C, hC, hupper, U, G, hfamily, ?_⟩
  exact tendsto_boundaryEnergyRemainder_superquadratic C hp hC γ hu hH hγ.aestronglyMeasurable hupper
    (smoothWeight_positive_ae_for_variation D hγ) U G (fun t => (hfamily t).1) (fun t => (hfamily t).2)

end WeightedCalderon.WeakProblem

end
