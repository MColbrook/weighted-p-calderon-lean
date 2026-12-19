module

public import SingularH10Source
public import SingularSourceRegularEquation
public import CompactBackgroundBounds

/-! A genuinely bounded singular source operator under the manuscript's
actual smooth positive weight and continuous fixed background, which may
have interior critical points. All numerical coefficient/background bounds
are derived from compactness. The actual source solutions lie in the
literal finite-energy H1-zero-trace class, are unique there, satisfy the
original divergence equation against every compact regular-set test, and
define a symmetric physical L2 operator.

This does not prove that a general nonlinear weak background has a
continuous gradient on the closure; that global C1 regularity result
remains separate. No distribution kernel or p>2 anchored restriction
estimate is claimed here. New bridge: Codex AI.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.SingularSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

 theorem exists_singular_source_operator_of_continuous_background
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m + 1))))) :
    ∃ S : Lp ℝ 2 (domainMeasure D.carrier) →L[ℝ]
        H¹₀((D.carrier : Set (Space (m + 1)))),
      (∀ F : Lp ℝ 2 (domainMeasure D.carrier),
        IsH10SourceSolution D p γ a F (S F) ∧
          (∀ U : H¹₀((D.carrier : Set (Space (m + 1)))),
            IsH10SourceSolution D p γ a F U → U = S F) ∧
          ∀ φ : SmoothTest D.carrier,
            (∀ x ∈ tsupport (φ : Space (m + 1) → ℝ), a x ≠ 0) →
            Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
              (wkpGradientCLM (S F).val x), gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ)
                (domainMeasure D.carrier) ∧
              Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
                (∫ x, ⟪fluxDerivative p (γ x) (a x)
                  (wkpGradientCLM (S F).val x), gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ
                    ∂domainMeasure D.carrier) =
                  ∫ x, F x * φ x ∂domainMeasure D.carrier) ∧
      ∀ F G : Lp ℝ 2 (domainMeasure D.carrier),
        ⟪wkpCoordinateCLM (baseIndex (m + 1) 1) (S F).val, G⟫_ℝ =
          ⟪F, wkpCoordinateCLM (baseIndex (m + 1) 1) (S G).val⟫_ℝ := by
  obtain ⟨c, hc, hclo⟩ := hγ.lower_bound_on_closure D
  obtain ⟨C, hC, hChi⟩ := hγ.bounded_on_closure D
  obtain ⟨N0, hN0⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn ha
  let N := |N0| + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hγm := hγ.aestronglyMeasurable
  have ham := continuousOn_closure_gradient_aestronglyMeasurable D a ha
  have hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hclo x (subset_closure hx)
  have hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (le_abs_self (γ x)).trans (hChi x (subset_closure hx))
  have haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (hN0 x (subset_closure hx)).trans
      ((le_abs_self N0).trans (by dsimp [N]; linarith))
  let I := h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound
  let R := sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound
  let S := I.comp R
  refine ⟨S, ?_, ?_⟩
  · intro F
    have hsol := h10SourceSolution D hp hp2 c N hc hN γ a hγm ham hγlo haBound F
    refine ⟨hsol, ?_, ?_⟩
    · intro U hU
      exact (exists_unique_H10_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound F).unique hU hsol
    · intro φ hregular
      exact source_equation_regular_test (D := D) (hp := hp) (hp2 := hp2)
        (c := c) (C := C) (N := N) (hc := hc) (hC := hC) (hN := hN)
        (γ := γ) (a := a) (hγm := hγm) (ham := ham) (hγlo := hγlo)
        (hγhi := hγhi) (haBound := haBound) (ha := ha.mono subset_closure)
        F φ hregular
  · intro F G
    change ⟪physicalSourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound F, G⟫_ℝ =
      ⟪F, physicalSourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound G⟫_ℝ
    exact physicalSourceOperator_symmetric D hp hp2 c N hc hN γ a hγm ham hγlo haBound F G

end WeightedCalderon.SingularSource

end
