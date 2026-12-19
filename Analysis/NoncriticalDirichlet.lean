module

public import NoncriticalExistenceAllDimensions
public import CompactWeakDensity
public import SmoothBoundaryDatum
public import WeakDirichletWellposed

/-!
# The actual smooth noncritical Dirichlet datum in source Theorem 1.2

The constructed wave is a true W^{1,p} weak solution against every actual
W0^{1,p} test, with canonical weak gradient. An actual globally smooth
compact function supplies the boundary datum and agrees with the wave on
the entire closed domain; equality of their genuine quotient traces is
proved. The existing actual weak Dirichlet uniqueness theorem identifies
this wave with the unique solution for that datum, up to almost everywhere
equality of value and gradient. No forward solution is supplied as input.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal ContDiff Distributions InnerProductSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3000000 in
theorem exists_smooth_noncritical_Dirichlet_datum
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ) :
    ∃ (f w : Space n → ℝ) (W : TopologicalSpace.Opens (Space n)),
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      MemW1p D.carrier p f (gradient f) ∧
      IsWeakSolution D.carrier p γ w (gradient w) ∧
      SameTrace D.carrier p w f (gradient w) (gradient f) ∧
      (∀ x ∈ closure (D.carrier : Set (Space n)), f x = w x) ∧
      closure (D.carrier : Set (Space n)) ⊆ (W : Set (Space n)) ∧
      ContDiffOn ℝ ∞ w (W : Set (Space n)) ∧
      (∀ x ∈ W, 0 < ‖gradient w x‖) ∧
      (∀ x ∈ W, (∑ i : Fin n, PDE.partialDeriv i
        (fun y => γ y * ‖gradient w y‖ ^ (p - 2) * gradient w y i) x) = 0) ∧
      ∀ (v : Space n → ℝ) (g : Space n → Space n),
        IsWeakSolution D.carrier p γ v g → SameTrace D.carrier p v f g (gradient f) →
        w =ᵐ[domainMeasure D.carrier] v ∧ gradient w =ᵐ[domainMeasure D.carrier] g := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨W, w, hΩW, hWc, hw, hne, hstrong, hweak⟩ :=
    exists_smooth_noncritical_solution_near_bounded_closure n hn p hp D.carrier D.bounded γ hγ
  have hwmem := memW1p_of_smooth_near_closure D p W hΩW w hw
  obtain ⟨O, hΩO, hγO⟩ := hγ.1
  let A : Set (Space n) := (W : Set (Space n)) ∩ (O : Set (Space n))
  have hA : IsOpen A := W.isOpen.inter O.isOpen
  have hFA := weighted_flux_contDiffOn_of_smooth_noncritical A hA p γ w
    (hγO.mono inter_subset_right) (hw.mono inter_subset_left)
    (fun x hx => norm_pos_iff.mp (hne x hx.1))
  have hFcont : ContinuousOn (fun x => flux p (γ x) (gradient w x))
      (closure (D.carrier : Set (Space n))) :=
    hFA.continuousOn.mono (fun x hx => ⟨hΩW hx, hΩO hx⟩)
  have hflux := continuousOn_closure_gradient_memLp D
    (fun x => flux p (γ x) (gradient w x)) hFcont
    (GraphDistribution.dualExponent (ENNReal.ofReal p))
  have hcompact := weighted_gradient_test_equation_restrict_of_weight_eq p D.carrier W
    (subset_closure.trans hΩW) γ γ w (fun x hx => rfl) hweak
  have hsolution := isWeakSolution_of_compact_tests_and_flux_memLp p hp γ w
    (gradient w) hwmem hflux hcompact
  obtain ⟨f, hf, hfc, hfvalue, hfgradient⟩ := exists_smooth_compact_boundary_extension D W hΩW w hw
  have hfmem : MemW1p D.carrier p f (gradient f) :=
    memW1p_of_smooth_near_closure D p (⊤ : TopologicalSpace.Opens (Space n))
      (subset_univ _) f hf.contDiffOn
  have htrace := sameTrace_of_eqOn_closure_with_gradient D p w f hfvalue hfgradient
  refine ⟨f, w, W, hf, hfc, hfmem, hsolution, htrace, hfvalue, hΩW, hw, hne, hstrong, ?_⟩
  intro v g hv hvtrace
  exact weakDirichlet_unique_of_smoothWeight D hn hγ hsolution hv
    (sameTrace_of_same_extension hp hsolution.2.1 hv.2.1 hfmem htrace hvtrace)


end WeightedCalderon.Nonlinear
