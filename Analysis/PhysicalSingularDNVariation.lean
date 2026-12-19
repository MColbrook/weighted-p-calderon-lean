module

public import PhysicalLowerDirection
public import SingularAdmissibleEnergyVariation
public import PhysicalConormalMinimum

/-!
# Actual singular physical boundary operator recovered from nonlinear DN energy

For an actual weak weighted p-harmonic background, p<2, and a real compact
smooth cutoff supported in a literal regular window, this constructs a
genuine bounded symmetric operator on physical H^(1/2) boundary data. Its
self-pairing is the complete two-sided second energy variation of the actual
nonlinear DN map along the actual localized boundary direction. Finite
quadratic energy and the boundary-space embedding are proved, not assumed.
No bound on any perturbed solution gradient is used.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal Sobolev

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

/-- The actual localized physical linearized boundary form at a weak background. -/
def singularPhysicalDNForm
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (δ : ℝ) (hδ : 0 < δ) (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  regularPhysicalBoundaryForm D hp hp2 (coefficientBound D hγ) δ (coefficientBound_nonneg D hγ) hδ
    γ g hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable
    ((smoothWeight_positive_ae_for_variation D hγ).mono (fun _ hx => hx.le))
    (coefficientBound_upper D hγ) χ hχ hχc

theorem singularPhysicalDNForm_symmetric
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (δ : ℝ) (hδ : 0 < δ) (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F H : BoundaryData D 2) :
    singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc F H =
      singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc H F :=
  regularPhysicalBoundaryForm_symmetric _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F H

/-- Every physical H^(1/2) direction has the actual singular second energy
variation, with the same real cutoff and the genuine nonlinear DN map. -/
theorem tendsto_physical_singularDN_energy_second_variation
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 1 < p) (hp2 : p < 2)
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) (hF : geometricTrace D hu.2.1 = boundaryValue D F)
    (δ : ℝ) (hδ : 0 < δ) (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hwindow : ∀ x ∈ tsupport χ, δ ≤ ‖g x‖) (Φ : BoundaryData D 2) :
    Tendsto (fun t : ℝ => (2 / t ^ 2) *
      (nonlinearBoundaryEnergy D hn hp γ hγ
        (F + t • physicalBoundaryDirectionLp D hp hp2 χ hχ hχc Φ) -
        nonlinearBoundaryEnergy D hn hp γ hγ F -
          t * nonlinearDN D hn hp γ hγ F (physicalBoundaryDirectionLp D hp hp2 χ hχ hχc Φ)))
      (𝓝[≠] 0) (𝓝 (singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc Φ Φ)) := by
  let U := physicalLowerCutoffLift D hp2 χ hχ hχc Φ
  let hU := atlasSobolev_memW1p U
  let hγnonneg := (smoothWeight_positive_ae_for_variation D hγ).mono (fun _ hx => hx.le)
  have hzero : SingularRecovery.IsAdmissible γ g (hU.gradient_memLp.toLp (atlasGradient U))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))) := by
    rw [physicalLowerCutoffLift_gradientLp]
    exact zero_admissible_physicalCutoffGradient D hp hp2 (coefficientBound D hγ) δ
      (coefficientBound_nonneg D hγ) hδ γ g hγ.aestronglyMeasurable
      hu.2.1.gradient_memLp.aestronglyMeasurable hγnonneg (coefficientBound_upper D hγ) χ hχ hχc hwindow Φ
  have hlim := tendsto_nonlinearDN_boundary_energy_second_variation_of_admissible D hn hp hp2 hγ hu hU F
    (physicalBoundaryDirectionLp D hp hp2 χ hχ hχc Φ) hF
    (physicalBoundaryDirectionLp_trace D hp hp2 χ hχ hχc Φ) hzero
  obtain ⟨c, hc, hlower⟩ := SmoothPositiveWeight.lower_bound_on_closure D hγ
  have hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hlower x (subset_closure hx)
  have hform := regularPhysicalBoundaryForm_self_eq_minimum D hp hp2 (coefficientBound D hγ) δ
    (coefficientBound_nonneg D hγ) hδ γ g hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable
    hγnonneg (coefficientBound_upper D hγ) χ hχ hχc c hc hγlo hu.2.1.gradient_memLp hwindow Φ
  rw [physicalLowerCutoffLift_gradientLp] at hlim
  unfold singularPhysicalDNForm
  rw [hform]
  exact hlim

end WeightedCalderon.WeakProblem

end
