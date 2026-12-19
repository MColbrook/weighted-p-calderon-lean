module

public import SingularNonlinearDNEnergyVariation

/-!
# Actual singular nonlinear DN energy limit for every finite admissible lift

The full two-sided energy limit only needs an actual Sobolev lift whose
literal quadratic energy is finite and whose actual gradient vanishes on
the background critical set. It does not need a pointwise gradient bound on
that lift. The following theorem uses the proved nonlinear forward problem,
sharp Gamma bounds and actual attained singular minimum. Physical regular
half-Sobolev lifts discharge this displayed variational-domain condition.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_singular_boundaryEnergyRemainder_limit_of_admissible
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m + 1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    {u H : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hu : IsWeakSolution D.carrier p γ u g) (hH : MemW1p D.carrier p H h)
    (hzero : SingularRecovery.IsAdmissible γ g (hH.gradient_memLp.toLp h)
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))))) :
    ∃ (V : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))))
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
  let C := coefficientBound D hγ
  have hC : 0 ≤ C := coefficientBound_nonneg D hγ
  have hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C := coefficientBound_upper D hγ
  have hγabs : ∀ᵐ x ∂domainMeasure D.carrier, |γ x| ≤ C := by
    filter_upwards [hγpos, hγhi] with x hx hxC
    rwa [abs_of_pos hx]
  let L : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier) := hH.gradient_memLp.toLp h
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

theorem tendsto_nonlinearDN_boundary_energy_second_variation_of_admissible
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 1 < p) (hp2 : p < 2)
    {γ u H : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (hH : MemW1p D.carrier p H h) (F Φ : BoundaryData D p)
    (hF : geometricTrace D hu.2.1 = boundaryValue D F)
    (hΦ : geometricTrace D hH = boundaryValue D Φ)
    (hzero : SingularRecovery.IsAdmissible γ g (hH.gradient_memLp.toLp h)
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))))) :
    Tendsto (fun t : ℝ => (2 / t ^ 2) *
      (nonlinearBoundaryEnergy D hn hp γ hγ (F + t • Φ) -
        nonlinearBoundaryEnergy D hn hp γ hγ F - t * nonlinearDN D hn hp γ hγ F Φ))
      (𝓝[≠] 0) (𝓝 (SingularRecovery.reducedQuadraticCost γ g (hH.gradient_memLp.toLp h))) := by
  obtain ⟨V, U, G, hV, hmin, hfamily, hlim⟩ :=
    exists_singular_boundaryEnergyRemainder_limit_of_admissible D hn hp hp2 γ hγ hu hH hzero
  let hweak : ∀ t, IsWeakSolution D.carrier p γ (U t) (G t) := fun t => (hfamily t).1
  have hliftTrace (t : ℝ) :
      geometricTrace D (hu.2.1.add (scale_memW1p t hH)) = boundaryValue D (F + t • Φ) := by
    calc
      _ = geometricTrace D hu.2.1 + t • geometricTrace D hH := by
        rw [geometricTrace_add D hu.2.1 (scale_memW1p t hH), geometricTrace_scale D t hH]
      _ = boundaryValue D F + t • boundaryValue D Φ := by rw [hF, hΦ]
      _ = _ := by rw [map_add, map_smul]
  have hphysical (t : ℝ) : geometricTrace D (hweak t).2.1 = boundaryValue D (F + t • Φ) :=
    ((geometricTrace_eq_iff_sameTrace D (hweak t).2.1 (hu.2.1.add (scale_memW1p t hH))).mpr
      (hfamily t).2).trans (hliftTrace t)
  have hpair : nonlinearDN D hn hp γ hγ F Φ = dnPairing D.carrier p γ g h :=
    nonlinearDN_apply D hn hp hγ hu F hF Φ hH hΦ
  have heq : (fun t : ℝ => (2 / t ^ 2) *
      (nonlinearBoundaryEnergy D hn hp γ hγ (F + t • Φ) -
        nonlinearBoundaryEnergy D hn hp γ hγ F - t * nonlinearDN D hn hp γ hγ F Φ)) =
      (fun t : ℝ => boundaryEnergyRemainder (Ω := D.carrier) (p := p) γ g (G t) h t) := by
    funext t
    unfold nonlinearBoundaryEnergy
    rw [← (energy_from_nonlinearDN D hn hp hγ (hweak t) (F + t • Φ) (hphysical t)).2,
      ← (energy_from_nonlinearDN D hn hp hγ hu F hF).2, hpair]
    rfl
  rwa [heq]

end WeightedCalderon.WeakProblem

end
