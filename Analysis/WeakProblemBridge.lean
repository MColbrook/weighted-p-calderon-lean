module

public import WeakProblem
public import FluxMonotonicity
public import EllipticPdes.Sobolev.WeakDeriv

/-!
# Reuse of actual weak-derivative uniqueness and weak PDE monotonicity

This module adapts the genuine bounded-domain weak-gradient model to Alejandro
Soto Franco's `EllipticPdes.HasWeakFDerivOn` and reuses its proved a.e. uniqueness.
The dependency is pinned at EllipticPDE commit
`216a5e796a8296878a5fe70b9bb4cfa4d0ea6538`, Apache-2.0, using the exact same
Lean 4.35.0 and Mathlib commit as this project. The differential is the actual
Riesz dual of the vector-valued weak gradient; it is not an unconstrained map.

The second argument uses the actual nonlinear strict monotonicity proved in
`FluxMonotonicity` to show that two actual weak solutions with the same
W_0^{1,p} quotient trace have the same weak gradient a.e. Equality of their
values still requires the zero-trace Poincare/constant argument. No forward
existence or inverse uniqueness theorem is assumed.

Authored by the Codex AI agent that authored WeakProblem. Independent review
of these new statements must be performed by a different reviewer.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

/-- A precise bridge to the existing distributional Frechet-derivative API.
The measure is the same actual Lebesgue restriction used in WeakProblem.
Test functions are supported inside Ω, so this is an interior weak derivative. -/
theorem MemW1p.toEllipticWeakFDerivOn {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (hp : 1 < p) :
    EllipticPdes.HasWeakFDerivOn Ω u
      (fun x => InnerProductSpace.toDual ℝ (Space n) (g x)) (domainMeasure Ω) := by
  let : IsLocallyFiniteMeasure (domainMeasure Ω) := by
    unfold domainMeasure
    infer_instance
  have hpenn : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hp)
  have huLocal : LocallyIntegrableOn u (Ω : Set (Space n)) (domainMeasure Ω) := by
    exact (hu.value_memLp.locallyIntegrable hpenn).locallyIntegrableOn (Ω : Set (Space n))
  intro v
  apply EllipticPdes.hasWeakLineDerivOn_iff.mpr
  refine ⟨huLocal, ?_, ?_⟩
  · have hgv : MemLp (fun x => ⟪g x, v⟫_ℝ) (ENNReal.ofReal p) (domainMeasure Ω) := by
      refine MemLp.ae_eq ?_
        ((InnerProductSpace.toDual ℝ (Space n) v).comp_memLp' hu.gradient_memLp)
      exact Filter.Eventually.of_forall (fun x => by
        simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply]
        exact (real_inner_comm v (g x)).symm)
    simpa only [InnerProductSpace.toDual_apply_apply] using
      (hgv.locallyIntegrable hpenn).locallyIntegrableOn (s := (Ω : Set (Space n)))
  · intro φ hφ hc hs
    let test : SmoothTest Ω := ⟨φ, hφ, hc, hs⟩
    have htest : (test : Space n → ℝ) = φ := rfl
    have h := (hu.weakGradient test v).2.2
    rw [htest] at h
    simpa only [InnerProductSpace.toDual_apply_apply, smul_eq_mul, mul_comm] using h

/-- Reuse of EllipticPDE's proved distributional derivative uniqueness.
This establishes that the weak-gradient witness in our Sobolev model is
unique almost everywhere, rather than treating it as arbitrary data. -/
theorem MemW1p.weakGradient_unique {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {u : Space n → ℝ} {g h : Space n → Space n}
    (hu : MemW1p Ω p u g) (hv : MemW1p Ω p u h) (hp : 1 < p) :
    g =ᵐ[domainMeasure Ω] h := by
  have heq := (hu.toEllipticWeakFDerivOn hp).ae_eq (hv.toEllipticWeakFDerivOn hp)
  have heq' : (fun x => InnerProductSpace.toDual ℝ (Space n) (g x)) =ᵐ[domainMeasure Ω]
      (fun x => InnerProductSpace.toDual ℝ (Space n) (h x)) := by
    simpa only [domainMeasure, Measure.restrict_restrict Ω.isOpen.measurableSet,
      inter_self] using heq
  filter_upwards [heq'] with x hx
  exact (InnerProductSpace.toDual ℝ (Space n)).injective hx

/-- The tested difference of the two actual fluxes is exactly the
monotonicity integrand from FluxMonotonicity. -/
theorem fluxPairDensity_difference {n : ℕ} (p : ℝ) (γ : Space n → ℝ)
    (g h : Space n → Space n) (x : Space n) :
    fluxPairDensity p γ g (fun y => g y - h y) x -
        fluxPairDensity p γ h (fun y => g y - h y) x =
      ⟪g x - h x, WeightedCalderon.flux p (γ x) (g x) -
        WeightedCalderon.flux p (γ x) (h x)⟫_ℝ := by
  simp only [fluxPairDensity, WeightedCalderon.flux, inner_sub_left,
    inner_sub_right, inner_smul_right]
  rw [real_inner_comm (h x) (g x)]

/-- Two genuine weak solutions with the same quotient trace have equal
gradients a.e. The proof tests both weak equations with their actual
difference and uses strict monotonicity and the actual zero-integral lemma.
Positive weights are required only a.e. on the actual domain. -/
theorem weakSolutions_gradient_unique_ae {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {γ u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hv : IsWeakSolution Ω p γ v h)
    (htrace : SameTrace Ω p u v g h)
    (hγ : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x) :
    g =ᵐ[domainMeasure Ω] h := by
  have hd : MemW1p Ω p (fun x => u x - v x) (fun x => g x - h x) :=
    hu.2.1.sub hv.2.1
  obtain ⟨hig, hzg⟩ := hu.2.2 (fun x => u x - v x) (fun x => g x - h x) hd htrace
  obtain ⟨hih, hzh⟩ := hv.2.2 (fun x => u x - v x) (fun x => g x - h x) hd htrace
  let D : Space n → ℝ :=
    fluxPairDensity p γ g (fun x => g x - h x) -
      fluxPairDensity p γ h (fun x => g x - h x)
  have hiD : Integrable D (domainMeasure Ω) := hig.sub hih
  have hzD : (∫ x, D x ∂domainMeasure Ω) = 0 := by
    change (∫ x, (fluxPairDensity p γ g (fun y => g y - h y) -
      fluxPairDensity p γ h (fun y => g y - h y)) x ∂domainMeasure Ω) = 0
    simp only [Pi.sub_apply]
    rw [integral_sub hig hih, hzg, hzh]
    ring
  have hnD : 0 ≤ᵐ[domainMeasure Ω] D := by
    filter_upwards [hγ] with x hx
    change 0 ≤ fluxPairDensity p γ g (fun y => g y - h y) x -
      fluxPairDensity p γ h (fun y => g y - h y) x
    rw [fluxPairDensity_difference]
    exact WeightedCalderon.flux_monotone p (γ x) hu.1 hx (g x) (h x)
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnD hiD).mp hzD
  filter_upwards [hγ, heq] with x hx hzero
  apply (WeightedCalderon.flux_monotonicity_eq_zero_iff p (γ x) hu.1 hx (g x) (h x)).mp
  simpa only [D, Pi.sub_apply, Pi.zero_apply, fluxPairDensity_difference] using hzero

/-- The same uniqueness-of-gradient conclusion under the manuscript's
pointwise positivity on the domain; positivity outside Ω is unnecessary. -/
theorem weakSolutions_gradient_unique {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {γ u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hv : IsWeakSolution Ω p γ v h)
    (htrace : SameTrace Ω p u v g h)
    (hγ : ∀ x ∈ (Ω : Set (Space n)), 0 < γ x) :
    g =ᵐ[domainMeasure Ω] h := by
  apply weakSolutions_gradient_unique_ae hu hv htrace
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hγ x hx

/-- A weight smooth on a neighbourhood of the closed domain is actually
measurable for restricted Lebesgue measure. Its arbitrary exterior values
are ignored only on the complement, which has zero restricted measure. -/
theorem SmoothPositiveWeight.aestronglyMeasurable {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {γ : Space n → ℝ}
    (hγ : SmoothPositiveWeight Ω γ) :
    AEStronglyMeasurable γ (domainMeasure Ω) := by
  classical
  obtain ⟨U, hU, hcont⟩ := hγ.1
  have hc : ContinuousOn γ (Ω : Set (Space n)) :=
    hcont.continuousOn.mono (subset_closure.trans hU)
  have hm : Measurable ((Ω : Set (Space n)).piecewise γ (fun _ => 0)) :=
    hc.measurable_piecewise continuousOn_const Ω.isOpen.measurableSet
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp [hx]

/-- Compactness of the actual bounded Euclidean domain's closure supplies
a finite nonnegative uniform bound on the actual smooth weight. -/
theorem SmoothPositiveWeight.bounded_on_closure {n : ℕ}
    (D : SmoothBoundedDomain n) {γ : Space n → ℝ}
    (hγ : SmoothPositiveWeight D.carrier γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure (D.carrier : Set (Space n)), |γ x| ≤ C := by
  obtain ⟨U, hU, hcont⟩ := hγ.1
  have hK : IsCompact (closure (D.carrier : Set (Space n))) := D.bounded.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.continuousOn.mono hU)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact le_trans (by simpa only [Real.norm_eq_abs] using hC x hx) (le_max_left _ _)

/-- The finite-energy/DN identity under the manuscript's actual smooth,
strictly positive weight and bounded smooth domain hypotheses. No extra
measurability or boundedness premise is left unproved in this statement. -/
theorem energy_from_dnPairing_of_smoothWeight {n : ℕ}
    (D : SmoothBoundedDomain n) {p : ℝ} {γ u H : Space n → ℝ}
    {g h : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g) (hH : MemW1p D.carrier p H h)
    (htrace : SameTrace D.carrier p H u h g) :
    Integrable (fun x => γ x * ‖g x‖ ^ p) (domainMeasure D.carrier) ∧
      energy D.carrier p γ g = (1 / p) * dnPairing D.carrier p γ g h := by
  obtain ⟨C, hC, hbound⟩ := SmoothPositiveWeight.bounded_on_closure D hγ
  apply energy_from_dnPairing_of_boundedWeight hu hH htrace hC hγ.aestronglyMeasurable
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact hbound x (subset_closure hx)

/-- The manuscript's positive smooth weight supplies the actual positivity
needed in the weak-solution monotonicity argument. -/
theorem weakSolutions_gradient_unique_of_smoothWeight {n : ℕ}
    (D : SmoothBoundedDomain n) {p : ℝ} {γ u v : Space n → ℝ}
    {g h : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g) (hv : IsWeakSolution D.carrier p γ v h)
    (htrace : SameTrace D.carrier p u v g h) :
    g =ᵐ[domainMeasure D.carrier] h := by
  apply weakSolutions_gradient_unique hu hv htrace
  intro x hx
  exact hγ.2 x (subset_closure hx)

end WeightedCalderon.WeakProblem

end
