module

public import SingularRegularTest

/-! The actual singular weighted source solution solves the literal local
inhomogeneous divergence equation on the regular set. Every genuine smooth
compact test there is proved admissible by compactness, not assumed to be
in the form class. Both Bochner products are integrable. No hypothesis is
imposed on the coefficient outside the actual domain, and interior critical
points are permitted outside the test support.
New bridge: Codex AI. Manuscript: source-riesz
and the regular-component source equation in local-source-kernels. -/

@[expose] public section

set_option quotPrecheck false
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

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (c C N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
  (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
  (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)
  (ha : ContinuousOn a (D.carrier : Set (Space (m + 1))))

local notation "hγnonneg" => hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
local notation "Z" => SingularCompletion.zeroFormSubmodule hp γ a hγm ham hγnonneg
local notation "I" => h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "R" => sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound

include C hC hγhi ha in
 theorem source_equation_regular_test
    (F : Lp ℝ 2 (domainMeasure D.carrier)) (φ : SmoothTest D.carrier)
    (hregular : ∀ x ∈ tsupport (φ : Space (m + 1) → ℝ), a x ≠ 0) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
      (wkpGradientCLM (I (R F)).val x), gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ)
        (domainMeasure D.carrier) ∧
      Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
        (∫ x, ⟪fluxDerivative p (γ x) (a x)
          (wkpGradientCLM (I (R F)).val x), gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ
            ∂domainMeasure D.carrier) =
          ∫ x, F x * φ x ∂domainMeasure D.carrier := by
  have hφ := regular_test_admissible D hp hp2 C hC γ a hγm ham hγnonneg hγhi ha φ hregular
  let V0 : Z := ⟨sourceTestGraph D φ, hφ⟩
  let w := gradientEmbedding D hp c hc γ a hγm ham hγlo V0
  have hIw : I w = zeroH10Linear D hp hp2 c N hc hN γ a hγm ham hγlo haBound V0 :=
    h10Representative_on_generator D hp hp2 c N hc hN γ a hγm ham hγlo haBound V0
  have hgrad : (wkpGradientCLM (I w).val : Space (m + 1) → Space (m + 1))
      =ᵐ[domainMeasure D.carrier] gradient (φ : Space (m + 1) → ℝ) := by
    rw [hIw]
    exact (zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound V0).2.trans
      (sourceTestGraph_gradient (p := p) D φ)
  have hbase : (valueMap D hp hp2 c N hc hN γ a hγm ham hγlo haBound w : Space (m + 1) → ℝ)
      =ᵐ[domainMeasure D.carrier] (φ : Space (m + 1) → ℝ) := by
    change (wkpCoordinateCLM (baseIndex (m + 1) 1) (I w).val : Space (m + 1) → ℝ)
      =ᵐ[domainMeasure D.carrier] (φ : Space (m + 1) → ℝ)
    rw [hIw]
    exact (zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound V0).1.trans
      (sourceTestGraph_value (p := p) D φ)
  obtain ⟨hi, heq⟩ := source_equation_original_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound F w
  have hpair : (fun x => ⟪wkpGradientCLM (I (R F)).val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (I w).val x)⟫_ℝ)
        =ᵐ[domainMeasure D.carrier]
      (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I (R F)).val x),
        gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ) := by
    filter_upwards [hgrad] with x hx
    rw [hx, fluxDerivative_symmetric, real_inner_comm]
  have hrhs : (fun x => F x * (valueMap D hp hp2 c N hc hN γ a hγm ham hγlo haBound w) x)
      =ᵐ[domainMeasure D.carrier] (fun x => F x * φ x) :=
    hbase.mono (fun x hx => congrArg (fun y => F x * y) hx)
  refine ⟨hi.congr hpair,
    (source_product_integrable D hp hp2 c N hc hN γ a hγm ham hγlo haBound F w).congr hrhs, ?_⟩
  exact (integral_congr_ae hpair).symm.trans (heq.trans (integral_congr_ae hrhs))

end WeightedCalderon.SingularSource

end
