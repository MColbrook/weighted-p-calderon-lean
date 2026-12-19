module

public import SingularQuadraticMinimum
public import SingularRegularLift
public import SmoothBoundaryEnergyVariation
public import GeometricDN

/-!
# Actual singular reduced boundary energy along regular lifts

The lift is an actual Sobolev function with bounded gradient supported where
the actual background is bounded away from zero. These explicit conditions
on the chosen lift imply finite quadratic energy. Actual perturbed solutions
come from the proved forward problem; neither a solution family nor a uniform
perturbed-gradient bound is assumed. The resulting minimiser belongs to the
original W₀^(1,p) affine trace class with zero gradient on the literal critical
set and finite quadratic energy. H₀¹ identification remains separate.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine singular boundary-energy variation and attained finite quadratic
minimum, with all coefficient bounds and solution families derived. -/
theorem exists_singular_boundaryEnergyRemainder_limit_of_smoothWeight
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m + 1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    {u H : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hu : IsWeakSolution D.carrier p γ u g) (hH : MemW1p D.carrier p H h)
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M)
    (hhbound : ∀ᵐ x ∂domainMeasure D.carrier, ‖h x‖ ≤ M)
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, h x = 0 ∨ δ ≤ ‖g x‖) :
    ∃ (V : W1p0 (ENNReal.ofReal p) (volume : Measure (Space (m + 1))) D.carrier)
      (U : ℝ → Space (m + 1) → ℝ) (G : ℝ → Space (m + 1) → Space (m + 1)),
      SingularRecovery.IsAdmissible γ g (hH.gradient_memLp.toLp h) V ∧
      SingularRecovery.quadraticCost γ g (hH.gradient_memLp.toLp h) V =
        SingularRecovery.reducedQuadraticCost γ g (hH.gradient_memLp.toLp h) ∧
      (∀ t, IsWeakSolution D.carrier p γ (U t) (G t) ∧
        SameTrace D.carrier p (U t) (fun x => u x + t * H x) (G t) (fun x => g x + t • h x)) ∧
      Tendsto (fun t => boundaryEnergyRemainder (Ω := D.carrier) (p := p) γ g (G t) h t)
        (𝓝[≠] 0) (𝓝 (SingularRecovery.reducedQuadraticCost γ g (hH.gradient_memLp.toLp h))) := by
  let _ : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  obtain ⟨c, hc, hlower⟩ := SmoothPositiveWeight.lower_bound_on_closure D hγ
  have hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hlower x (subset_closure hx)
  have hγpos := smoothWeight_positive_ae_for_variation D hγ
  have hγnonneg := hγpos.mono (fun _ hx => hx.le)
  let C := coefficientBound D hγ
  have hC : 0 ≤ C := coefficientBound_nonneg D hγ
  have hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C := coefficientBound_upper D hγ
  have hγabs : ∀ᵐ x ∂domainMeasure D.carrier, |γ x| ≤ C := by
    filter_upwards [hγpos, hγhi] with x hx hxC
    rwa [abs_of_pos hx]
  let L : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier) := hH.gradient_memLp.toLp h
  have hLbound : ∀ᵐ x ∂domainMeasure D.carrier, ‖L x‖ ≤ M := by
    filter_upwards [hH.gradient_memLp.coeFn_toLp, hhbound] with x hx hb
    rwa [hx]
  have hLwindow : ∀ᵐ x ∂domainMeasure D.carrier, L x = 0 ∨ δ ≤ ‖g x‖ := by
    filter_upwards [hH.gradient_memLp.coeFn_toLp, hwindow] with x hx hw
    rwa [hx]
  have hzero := SingularRecovery.zero_admissible_of_regular_lift C δ M hp hp2 hC hδ hM
    γ g hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable hγnonneg hγhi L hLbound hLwindow
  have hex : ∃ V, SingularRecovery.IsAdmissible γ g L V := ⟨0, hzero⟩
  obtain ⟨V, hV, hmin⟩ := SingularRecovery.exists_quadratic_minimizer c C hp hp2 hc hC D.bounded
    γ g hγ.aestronglyMeasurable hγlo hγhi hu.2.1.gradient_memLp L hex
  have hlim := SingularRecovery.tendsto_reducedRemainderCost_singular c C hp hp2 hc hC D.bounded
    γ g hγ.aestronglyMeasurable hγlo hγhi hu.2.1.gradient_memLp L hex
  obtain ⟨U, G, hfamily⟩ := exists_affine_trace_weak_solution_family D hn hp γ hγ hu hH
  refine ⟨V, U, G, hV, hmin, hfamily, ?_⟩
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (boundaryEnergyRemainder_eq_reduced_of_solution hu (hfamily t).1 hH
    (hfamily t).2 ht hC hγ.aestronglyMeasurable hγabs hγpos).symm

end WeightedCalderon.WeakProblem

end
