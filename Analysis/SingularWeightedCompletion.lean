module

public import SingularQuadraticAlgebra
public import SingularQuadraticMinimum
public import WeightedGradientCompletion

/-!
# Actual Hilbert completion of singular finite-energy zero-trace gradients

The domain is an actual submodule of W₀^(1,p), defined by the literal critical
constraint and genuine quadratic integrability. Its actual square-root
weighted gradients form a linear subspace of actual L2; the closure is a
proved closed Hilbert subspace. This constructs the space instead of assuming
an affine projection or analytic bridge. H₀¹ identification remains separate.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.SingularCompletion

open EllipticPdes Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def zeroFormSubmodule (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) :
    Submodule ℝ (W1p0 (ENNReal.ofReal p) μ Ω) where
  carrier := {V | SingularRecovery.IsAdmissible γ a (0 : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) V}
  zero_mem' := by
    change SingularRecovery.IsAdmissible γ a (0 : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (0 : W1p0 (ENNReal.ofReal p) μ Ω)
    have hz := Lp.coeFn_zero E (ENNReal.ofReal p) (μ.restrict Ω)
    constructor
    · filter_upwards [hz] with x hx hax
      simpa only [map_zero, add_zero, Pi.zero_apply] using hx
    · apply (integrable_zero E ℝ (μ.restrict Ω)).congr
      filter_upwards [hz] with x hx
      simp only [map_zero, add_zero, hx, Pi.zero_apply, inner_zero_left]
  add_mem' := by
    intro U V hU hV
    change SingularRecovery.IsAdmissible γ a 0 (U + V)
    simpa only [add_zero] using SingularRecovery.isAdmissible_add hp γ a hγm ham hγnonneg
      (0 : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) 0 U V hU hV
  smul_mem' := by
    intro s V hV
    change SingularRecovery.IsAdmissible γ a 0 (s • V)
    simpa only [smul_zero] using SingularRecovery.isAdmissible_smul s γ a
      (0 : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) V hV

def quadraticField (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (b : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (hQ : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) (μ.restrict Ω)) :
    Lp E 2 (μ.restrict Ω) :=
  (tensorSqrt_memLp_two_of_quadratic p hp γ a b hγm ham (Lp.memLp b).aestronglyMeasurable hγnonneg hQ).toLp
    (fun x => tensorSqrt p (γ x) (a x) (b x))

theorem coeFn_quadraticField (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (b : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (hQ : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) (μ.restrict Ω)) :
    quadraticField hp γ a hγm ham hγnonneg b hQ =ᵐ[μ.restrict Ω]
      (fun x => tensorSqrt p (γ x) (a x) (b x)) :=
  (tensorSqrt_memLp_two_of_quadratic p hp γ a b hγm ham (Lp.memLp b).aestronglyMeasurable hγnonneg hQ).coeFn_toLp

theorem norm_quadraticField_sq (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (b : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (hQ : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) (μ.restrict Ω)) :
    ‖quadraticField hp γ a hγm ham hγnonneg b hQ‖ ^ 2 =
      ∫ x, ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ ∂μ.restrict Ω := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_quadraticField hp γ a hγm ham hγnonneg b hQ, hγnonneg] with x hx hγx
  rw [hx, tensorSqrt_inner p (γ x) hp hγx]

def zeroWeightedGradient (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) :
    zeroFormSubmodule hp γ a hγm ham hγnonneg →ₗ[ℝ] Lp E 2 (μ.restrict Ω) := by
  let T (V : zeroFormSubmodule hp γ a hγm ham hγnonneg) : Lp E 2 (μ.restrict Ω) :=
    quadraticField hp γ a hγm ham hγnonneg (DirichletGraph.vectorGradient V.1)
      (by simpa only [zero_add] using V.2.2)
  have hT (V : zeroFormSubmodule hp γ a hγm ham hγnonneg) :
      T V =ᵐ[μ.restrict Ω] (fun x => tensorSqrt p (γ x) (a x) (DirichletGraph.vectorGradient V.1 x)) :=
    coeFn_quadraticField hp γ a hγm ham hγnonneg _ _
  refine {toFun := T, map_add' := ?_, map_smul' := ?_}
  · intro U V
    have hsum := hT (U + V)
    simp only [Submodule.coe_add, map_add] at hsum
    apply Lp.ext
    filter_upwards [hsum, hT U, hT V, Lp.coeFn_add (DirichletGraph.vectorGradient U.1) (DirichletGraph.vectorGradient V.1),
      Lp.coeFn_add (T U) (T V)] with x hs hu hv hi ho
    simp only [Pi.add_apply] at hi ho
    rw [hs, ho, hu, hv, hi, map_add]
  · intro s V
    have hscaled := hT (s • V)
    simp only [Submodule.coe_smul, map_smul] at hscaled
    apply Lp.ext
    filter_upwards [hscaled, hT V, Lp.coeFn_smul s (DirichletGraph.vectorGradient V.1), Lp.coeFn_smul s (T V)] with x hs hv hi ho
    simp only [Pi.smul_apply] at hi ho
    simp only [RingHom.id_apply]
    rw [hs, ho, hv, hi, map_smul]

def weightedGradientClosure (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) : ClosedSubmodule ℝ (Lp E 2 (μ.restrict Ω)) :=
  {toSubmodule := (LinearMap.range (zeroWeightedGradient hp γ a hγm ham hγnonneg)).topologicalClosure
   isClosed' := Submodule.isClosed_topologicalClosure _}

theorem weightedGradient_mem_closure (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (V : zeroFormSubmodule hp γ a hγm ham hγnonneg) :
    zeroWeightedGradient hp γ a hγm ham hγnonneg V ∈ weightedGradientClosure hp γ a hγm ham hγnonneg :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ V)

end WeightedCalderon.SingularCompletion

end
