module

public import GeometricBoundaryData
public import FluxFunctional

/-!
# Actual boundary DN functionals and extension independence

The test-data domain is the genuine Banach graph of physical fractional
boundary functions. Its bounded linear lifting and actual Sobolev gradient
are composed with the proved weighted Holder pairing. This constructs a
bounded linear DN functional, with its exact coefficient integral, rather
than assuming a dual-space bound or a trace/extension bridge.

For an actual weak weighted p-harmonic solution the formula is independent
of every admissible actual Sobolev extension of the geometric test trace.
The value depends only on the solution's physical boundary trace, and its
self-evaluation recovers the actual finite p-energy.

Reused analytic foundations and attribution are recorded in the imported
modules: Mathlib, EllipticPDE, and the selectively ported PDEAtlas proofs,
all checked under the project's frozen Lean 4.35.0 / Mathlib pin.
Author of the new DN bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryFractional

open scoped ENNReal

variable {k : ℕ} {Ω : Set (Euclidean (k + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (k + 1) Ω]
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Operator composition on the actual fractional graph, with its inherited
normed-space instances fixed before instantiating the manuscript domain. -/
theorem norm_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] ℝ) (L : Space (Ω := Ω) q →L[ℝ] E) :
    ‖T.comp L‖ ≤ ‖T‖ * ‖L‖ := by
  letI : NormedSpace ℝ (Space (Ω := Ω) q) :=
    Submodule.normedSpace (𝕜 := ℝ) (R := ℝ)
      (graphSubmodule (Ω := Ω) q).toSubmodule
  exact ContinuousLinearMap.opNorm_comp_le
    (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := Space (Ω := Ω) q) (F := E) (G := ℝ) T L

end WeightedCalderon.BoundaryFractional

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Actual base-measure Lp gradient classes on the source domain. -/
abbrev GradientLp (D : SmoothBoundedDomain (m + 1)) (p : ℝ) :=
  Lp (Space (m + 1)) (ENNReal.ofReal p)
    (volume.restrict (D.carrier : Set (Space (m + 1))))

/-- The actual bounded linear gradient of the bounded boundary lifting. -/
def boundaryGradientLifting (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) :
    BoundaryData D p →L[ℝ] GradientLp D p :=
  (wkpGradientCLM (n := m + 1) (p := ENNReal.ofReal p)
    (Ω := (D.carrier : Set (Space (m + 1))))).comp (boundaryLifting D hp)

/-- The actual bounded linear boundary flux for a fixed actual gradient class. -/
def boundaryFlux (D : SmoothBoundedDomain (m + 1)) (γ : Space (m + 1) → ℝ)
    (C : ℝ) (hupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (hp : 1 < p) (G : GradientLp D p) : BoundaryData D p →L[ℝ] ℝ :=
  (FluxFunctional.pairing (μ := volume.restrict (D.carrier : Set (Space (m + 1))))
    γ C hupper hp G).comp (boundaryGradientLifting D hp)

/-- The bounded boundary flux has exactly the manuscript's actual integral. -/
theorem boundaryFlux_apply (D : SmoothBoundedDomain (m + 1))
    (γ : Space (m + 1) → ℝ) (C : ℝ)
    (hupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C) (hp : 1 < p)
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγp : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (G : GradientLp D p) (F : BoundaryData D p) :
    boundaryFlux D γ C hupper hp G F =
      dnPairing D.carrier p γ (G : Space (m + 1) → Space (m + 1))
        (atlasGradient (boundaryLifting D hp F)) := by
  rw [boundaryFlux, ContinuousLinearMap.comp_apply]
  simpa only [dnPairing, fluxPairDensity, domainMeasure, boundaryGradientLifting,
    ContinuousLinearMap.comp_apply, atlasGradient] using
    FluxFunctional.pairing_apply (μ := volume.restrict (D.carrier : Set (Space (m + 1))))
      γ C hupper hp hγm hγp G (boundaryGradientLifting D hp F)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- An actual operator-norm bound, with constants supplied by the actual
weighted Lp identity and actual bounded boundary-gradient lifting. -/
theorem norm_boundaryFlux_le (D : SmoothBoundedDomain (m + 1))
    (γ : Space (m + 1) → ℝ) (C : ℝ)
    (hupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C) (hp : 1 < p)
    (G : GradientLp D p) :
    ‖boundaryFlux D γ C hupper hp G‖ ≤
      (‖WeightedLp.toWeighted (volume.restrict (D.carrier : Set (Space (m + 1))))
          γ C hupper G‖ ^ (p - 1) *
        ‖(WeightedLp.toWeighted (volume.restrict (D.carrier : Set (Space (m + 1))))
          γ C hupper : GradientLp D p →L[ℝ]
            Lp (Space (m + 1)) (ENNReal.ofReal p)
              (WeightedLp.weightMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) γ))‖) *
        ‖boundaryGradientLifting D hp‖ := by
  letI := D.geometricAtlas
  have hcomp := BoundaryFractional.norm_comp_le (Ω := (D.carrier : Set (Space (m + 1))))
    (FluxFunctional.pairing (μ := volume.restrict (D.carrier : Set (Space (m + 1))))
      γ C hupper hp G) (boundaryGradientLifting D hp)
  have hflux := FluxFunctional.norm_pairing_le
    (μ := volume.restrict (D.carrier : Set (Space (m + 1)))) γ C hupper hp G
  exact hcomp.trans (mul_le_mul_of_nonneg_right hflux
    (norm_nonneg (boundaryGradientLifting D hp)))

/-- A finite nonnegative coefficient bound obtained from actual smoothness on
the compact closure, rather than supplied as a new manuscript assumption. -/
def coefficientBound (D : SmoothBoundedDomain (m + 1))
    {γ : Space (m + 1) → ℝ} (hγ : SmoothPositiveWeight D.carrier γ) : ℝ :=
  (SmoothPositiveWeight.bounded_on_closure D hγ).choose

theorem coefficientBound_nonneg (D : SmoothBoundedDomain (m + 1))
    {γ : Space (m + 1) → ℝ} (hγ : SmoothPositiveWeight D.carrier γ) :
    0 ≤ coefficientBound D hγ :=
  (SmoothPositiveWeight.bounded_on_closure D hγ).choose_spec.1

theorem coefficientBound_abs (D : SmoothBoundedDomain (m + 1))
    {γ : Space (m + 1) → ℝ} (hγ : SmoothPositiveWeight D.carrier γ) :
    ∀ᵐ x ∂domainMeasure D.carrier, |γ x| ≤ coefficientBound D hγ := by
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact (SmoothPositiveWeight.bounded_on_closure D hγ).choose_spec.2 x (subset_closure hx)

theorem coefficientBound_upper (D : SmoothBoundedDomain (m + 1))
    {γ : Space (m + 1) → ℝ} (hγ : SmoothPositiveWeight D.carrier γ) :
    ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ coefficientBound D hγ :=
  (coefficientBound_abs D hγ).mono (fun x hx ↦ (le_abs_self (γ x)).trans hx)

theorem smoothWeight_nonneg_ae (D : SmoothBoundedDomain (m + 1))
    {γ : Space (m + 1) → ℝ} (hγ : SmoothPositiveWeight D.carrier γ) :
    ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x := by
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact (hγ.2 x (subset_closure hx)).le

/-- The actual solution gradient as a genuine Lp class. -/
def solutionGradientLp (D : SmoothBoundedDomain (m + 1))
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hu : IsWeakSolution D.carrier p γ u g) : GradientLp D p :=
  hu.2.1.gradient_memLp.toLp (μ := volume.restrict (D.carrier : Set (Space (m + 1)))) g

theorem solutionGradientLp_coe (D : SmoothBoundedDomain (m + 1))
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hu : IsWeakSolution D.carrier p γ u g) :
    (solutionGradientLp D hu : Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier] g :=
  hu.2.1.gradient_memLp.coeFn_toLp

/-- The actual boundary DN functional of a genuine weak solution. It is an
element of the genuine fractional boundary dual, by construction. -/
def weakDN (D : SmoothBoundedDomain (m + 1))
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g) :
    BoundaryData D p →L[ℝ] ℝ :=
  boundaryFlux D γ (coefficientBound D hγ) (coefficientBound_upper D hγ) hu.1
    (solutionGradientLp D hu)

/-- Its value is the actual coefficient-flux pairing with the actual bounded
Sobolev lifting of the test datum. -/
theorem weakDN_apply_lifting (D : SmoothBoundedDomain (m + 1))
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) :
    weakDN D hγ hu F =
      dnPairing D.carrier p γ g (atlasGradient (boundaryLifting D hu.1 F)) := by
  rw [weakDN, boundaryFlux_apply D γ _ _ hu.1 hγ.aestronglyMeasurable
    (smoothWeight_nonneg_ae D hγ)]
  unfold dnPairing
  apply integral_congr_ae
  filter_upwards [solutionGradientLp_coe D hu] with x hx
  simp only [fluxPairDensity, hx]

/-- The DN value equals the coefficient pairing for every genuine Sobolev
extension of the physical geometric test trace. -/
theorem weakDN_extension_independent (D : SmoothBoundedDomain (m + 1))
    {γ u H : Space (m + 1) → ℝ}
    {g h : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) (hH : MemW1p D.carrier p H h)
    (htrace : geometricTrace D hH = boundaryValue D F) :
    weakDN D hγ hu F = dnPairing D.carrier p γ g h := by
  rw [weakDN_apply_lifting]
  let U := boundaryLifting D hu.1 F
  have hU := atlasSobolev_memW1p U
  have hsame : SameTrace D.carrier p (atlasValue U) H (atlasGradient U) h := by
    apply (geometricTrace_eq_iff_sameTrace D hU hH).mp
    exact (geometricTrace_boundaryLifting D hu.1 F).trans htrace.symm
  apply dnPairing_extension_independent hu hU hH hsame
  · exact fluxPairDensity_integrable D.carrier p (coefficientBound D hγ) hu.1
      (coefficientBound_nonneg D hγ) γ g (atlasGradient U) hγ.aestronglyMeasurable
      (coefficientBound_abs D hγ) hu.2.1.gradient_memLp hU.gradient_memLp
  · exact fluxPairDensity_integrable D.carrier p (coefficientBound D hγ) hu.1
      (coefficientBound_nonneg D hγ) γ g h hγ.aestronglyMeasurable
      (coefficientBound_abs D hγ) hu.2.1.gradient_memLp hH.gradient_memLp

/-- The bounded DN functional is independent of the actual weak-solution
representative for a fixed physical boundary trace. -/
theorem weakDN_eq_of_geometricTrace_eq (D : SmoothBoundedDomain (m + 1))
    {γ u v : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g) (hv : IsWeakSolution D.carrier p γ v h)
    (htrace : geometricTrace D hu.2.1 = geometricTrace D hv.2.1) :
    weakDN D hγ hu = weakDN D hγ hv := by
  have hg := weakSolutions_gradient_unique_of_smoothWeight D hγ hu hv
    ((geometricTrace_eq_iff_sameTrace D hu.2.1 hv.2.1).mp htrace)
  apply ContinuousLinearMap.ext
  intro F
  rw [weakDN_apply_lifting, weakDN_apply_lifting]
  unfold dnPairing
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  simp only [fluxPairDensity, hx]

/-- The finite p-energy is exactly one over p times the actual DN
self-evaluation on the physical geometric boundary datum. -/
theorem energy_from_weakDN (D : SmoothBoundedDomain (m + 1))
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) (htrace : geometricTrace D hu.2.1 = boundaryValue D F) :
    Integrable (fun x ↦ γ x * ‖g x‖ ^ p) (domainMeasure D.carrier) ∧
      energy D.carrier p γ g = (1 / p) * weakDN D hγ hu F := by
  have hU := atlasSobolev_memW1p (boundaryLifting D hu.1 F)
  have hsame := (geometricTrace_eq_iff_sameTrace D hU hu.2.1).mp
    ((geometricTrace_boundaryLifting D hu.1 F).trans htrace.symm)
  have he := energy_from_dnPairing_of_smoothWeight D hγ hu hU hsame
  refine ⟨he.1, ?_⟩
  rw [weakDN_apply_lifting]
  exact he.2

end WeightedCalderon.WeakProblem
