module

public import SingularSourceNonnegative
public import SingularSmoothBackgroundSource

/-! A genuinely constructed positive global singular source operator
under the manuscript's actual smooth positive weight and continuous fixed
background. Critical gradients are permitted, and no global upper
ellipticity or positivity certificate is supplied. Numerical bands are
derived from compactness; the constrained finite-energy negative test
proves order positivity. The still separate nonlinear theorem producing
a continuous background gradient is not claimed here.
New assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))

include hp hp2 hγ ha in
 theorem h10SourceSolution_nonnegative_of_continuous_background
    (F : Lp ℝ 2 (domainMeasure D.carrier)) (hF : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ F x)
    (U : H¹₀((D.carrier : Set (Space (m+1))))) (hU : IsH10SourceSolution D p γ a F U) :
    ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ wkpBaseCoordinateCLM U.val x := by
  obtain ⟨c,hc,hclo⟩ := hγ.lower_bound_on_closure D
  obtain ⟨N0,hN0⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn ha
  let N := |N0|+1
  have hN : 0 < N := by dsimp [N];positivity
  have hγm := hγ.aestronglyMeasurable
  have ham := continuousOn_closure_gradient_aestronglyMeasurable D a ha
  have hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hclo x (subset_closure hx)
  have haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (hN0 x (subset_closure hx)).trans ((le_abs_self N0).trans (by dsimp [N];linarith))
  exact h10SourceSolution_nonnegative D hp hp2 c N hc hN γ a hγm ham hγlo haBound F hF U hU

 def actualSingularSource : Lp ℝ 2 (domainMeasure D.carrier) →L[ℝ]
    H¹₀((D.carrier : Set (Space (m+1)))) :=
  (exists_singular_source_operator_of_continuous_background D hp hp2 γ a hγ ha).choose

local notation "S" => actualSingularSource D hp hp2 γ a hγ ha

 theorem actualSingularSource_isSolution (F : Lp ℝ 2 (domainMeasure D.carrier)) :
    IsH10SourceSolution D p γ a F (S F) :=
  ((exists_singular_source_operator_of_continuous_background D hp hp2 γ a hγ ha).choose_spec.1 F).1

 theorem actualSingularSource_nonnegative (F : Lp ℝ 2 (domainMeasure D.carrier))
    (hF : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ F x) :
    ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ wkpBaseCoordinateCLM (S F).val x :=
  h10SourceSolution_nonnegative_of_continuous_background D hp hp2 γ a hγ ha F hF (S F)
    (actualSingularSource_isSolution D hp hp2 γ a hγ ha F)

 theorem actualSingularSource_value_symmetry (F G : Lp ℝ 2 (domainMeasure D.carrier)) :
    ⟪wkpBaseCoordinateCLM (S F).val,G⟫_ℝ = ⟪F,wkpBaseCoordinateCLM (S G).val⟫_ℝ :=
  (exists_singular_source_operator_of_continuous_background D hp hp2 γ a hγ ha).choose_spec.2 F G

 theorem actualSingularSource_smoothTest (F : Lp ℝ 2 (domainMeasure D.carrier))
    (φ : SmoothTest D.carrier) (hr : ∀ x ∈ tsupport (φ : Space (m+1) → ℝ), a x ≠ 0) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S F).val x),
      gradient (φ : Space (m+1) → ℝ) x⟫_ℝ) (domainMeasure D.carrier) ∧
    Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S F).val x),
        gradient (φ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier) =
        ∫ x, F x * φ x ∂domainMeasure D.carrier :=
  ((exists_singular_source_operator_of_continuous_background D hp hp2 γ a hγ ha).choose_spec.1 F).2.2 φ hr

end WeightedCalderon.SingularSource
end
