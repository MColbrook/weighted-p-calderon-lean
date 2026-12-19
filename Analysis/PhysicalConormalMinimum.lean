module

public import PhysicalQuadraticMinimum

/-!
# Actual physical variational conormal formula at the singular minimizer

For every physical half-Sobolev datum the projected weighted vector is
proved to be the literal square-root tensor of an actual affine Sobolev
minimizer. Pairing with another localized physical lift is therefore the
integral of the manuscript's actual Frechet flux derivative. Integrability
is proved from the two actual L2 weighted fields. No abstract PDE-solution
field or assumed conormal formula is used.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

/-- The actual singular minimizer realizes the physical variational conormal
pairing for every physical half-Sobolev test datum. -/
theorem exists_regularPhysical_conormal_minimizer
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (c C δ : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hwindow : ∀ x ∈ tsupport χ, δ ≤ ‖a x‖) (F : BoundaryData D 2) :
    let hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
    let G : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))) := physicalCutoffGradientLp D hp2 χ hχ hχc F
    ∃ V : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))),
      SingularRecovery.IsAdmissible γ a G V ∧
      SingularRecovery.quadraticCost γ a G V = SingularRecovery.reducedQuadraticCost γ a G ∧
      ∀ H : BoundaryData D 2,
        Integrable (fun x => ⟪(G + DirichletGraph.vectorGradient V) x,
          fluxDerivative p (γ x) (a x)
            (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc H) x)⟫_ℝ)
              (domainMeasure D.carrier) ∧
        regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ha.aestronglyMeasurable hγnonneg hγhi χ hχ hχc F H =
          ∫ x, ⟪(G + DirichletGraph.vectorGradient V) x,
            fluxDerivative p (γ x) (a x)
              (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc H) x)⟫_ℝ ∂domainMeasure D.carrier := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  let hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  let G : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))) := physicalCutoffGradientLp D hp2 χ hχ hχc F
  have hG := zero_admissible_physicalCutoffGradient D hp hp2 C δ hC hδ γ a hγm ha.aestronglyMeasurable hγnonneg hγhi χ hχ hχc hwindow F
  obtain ⟨V, hV, hmin⟩ := SingularRecovery.exists_quadratic_minimizer c C hp hp2 hc hC D.bounded
    γ a hγm hγlo hγhi ha G ⟨0, hG⟩
  have hrepr := SingularCompletion.minimizer_eq_residual hp γ a hγm ha.aestronglyMeasurable hγnonneg G hG V hV hmin
  have hfield := quadraticField_physicalCutoffGradient D hp hp2 C δ hC hδ γ a hγm ha.aestronglyMeasurable hγnonneg hγhi χ hχ hχc hwindow F
  rw [hfield] at hrepr
  let r := regularPhysicalMinimizer D hp hp2 C δ hC hδ γ a hγm ha.aestronglyMeasurable hγnonneg hγhi χ hχ hχc F
  have hrepeq : SingularCompletion.quadraticField hp γ a hγm ha.aestronglyMeasurable hγnonneg
      (G + DirichletGraph.vectorGradient V) hV.2 = r := hrepr
  have hrAE : (r : Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier]
      (fun x => tensorSqrt p (γ x) (a x) ((G + DirichletGraph.vectorGradient V) x)) := by
    rw [← hrepeq]
    exact SingularCompletion.coeFn_quadraticField hp γ a hγm ha.aestronglyMeasurable hγnonneg _ hV.2
  refine ⟨V, hV, hmin, ?_⟩
  intro H
  let L := regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ha.aestronglyMeasurable hγnonneg hγhi χ hχ hχc H
  have hAE : (fun x => ⟪r x, L x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      (fun x => ⟪(G + DirichletGraph.vectorGradient V) x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc H) x)⟫_ℝ) := by
    filter_upwards [hrAE, coeFn_regularPhysicalTensorLift D hp hp2 C δ hC hδ γ a hγm ha.aestronglyMeasurable hγnonneg hγhi χ hχ hχc hwindow H,
      hγnonneg] with x hrx hLx hγx
    change ⟪r x, L x⟫_ℝ = _
    rw [hrx, hLx]
    exact tensorSqrt_inner p (γ x) hp hγx (a x) _ _
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) r L).congr hAE, ?_⟩
  unfold regularPhysicalBoundaryForm
  rw [HilbertBoundary.projectedBoundaryForm_conormal, L2.inner_def]
  exact integral_congr_ae hAE

end WeightedCalderon.WeakProblem

end
