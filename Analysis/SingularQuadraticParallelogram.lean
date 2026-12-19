module

public import SingularQuadraticAlgebra

/-! Actual pointwise and integrated parallelogram identities for affine
finite-energy Sobolev competitors. All four displayed integrals have their
actual integrability proved before the integral identities are used. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.SingularRecovery

open EllipticPdes Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem isAdmissible_sub (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω)) (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G H : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (U V : W1p0 (ENNReal.ofReal p) μ Ω)
    (hU : IsAdmissible γ a G U) (hV : IsAdmissible γ a H V) :
    IsAdmissible γ a (G - H) (U - V) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using isAdmissible_add hp γ a hγm ham hγnonneg
    G ((-1 : ℝ) • H) U ((-1 : ℝ) • V) hU (isAdmissible_smul (-1) γ a H V hV)

theorem quadraticCost_parallelogram (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω)) (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G H : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (U V : W1p0 (ENNReal.ofReal p) μ Ω)
    (hU : IsAdmissible γ a G U) (hV : IsAdmissible γ a H V) :
    quadraticCost γ a (G + H) (U + V) + quadraticCost γ a (G - H) (U - V) =
      2 * quadraticCost γ a G U + 2 * quadraticCost γ a H V := by
  let bU := G + DirichletGraph.vectorGradient U
  let bV := H + DirichletGraph.vectorGradient V
  let qU : E → ℝ := fun x => ⟪bU x, fluxDerivative p (γ x) (a x) (bU x)⟫_ℝ
  let qV : E → ℝ := fun x => ⟪bV x, fluxDerivative p (γ x) (a x) (bV x)⟫_ℝ
  let qP : E → ℝ := fun x => ⟪bU x + bV x, fluxDerivative p (γ x) (a x) (bU x + bV x)⟫_ℝ
  let qM : E → ℝ := fun x => ⟪bU x - bV x, fluxDerivative p (γ x) (a x) (bU x - bV x)⟫_ℝ
  have hQU : Integrable qU (μ.restrict Ω) := hU.2
  have hQV : Integrable qV (μ.restrict Ω) := hV.2
  have hQP : Integrable qP (μ.restrict Ω) := quadratic_integrable_add p hp γ a bU bV hγm ham
    (Lp.memLp bU).aestronglyMeasurable (Lp.memLp bV).aestronglyMeasurable hγnonneg hQU hQV
  have hQM : Integrable qM (μ.restrict Ω) := quadratic_integrable_sub p hp γ a bU bV hγm ham
    (Lp.memLp bU).aestronglyMeasurable (Lp.memLp bV).aestronglyMeasurable hγnonneg hQU hQV
  have hsumEq : (G + H) + DirichletGraph.vectorGradient (U + V) = bU + bV := by
    dsimp [bU, bV]
    rw [map_add]
    abel
  have hsubEq : (G - H) + DirichletGraph.vectorGradient (U - V) = bU - bV := by
    dsimp [bU, bV]
    rw [map_sub]
    abel
  have hplusCost : quadraticCost γ a (G + H) (U + V) = ∫ x, qP x ∂μ.restrict Ω := by
    unfold quadraticCost
    rw [hsumEq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add bU bV] with x hx
    simp only [Pi.add_apply] at hx
    rw [hx]
  have hminusCost : quadraticCost γ a (G - H) (U - V) = ∫ x, qM x ∂μ.restrict Ω := by
    unfold quadraticCost
    rw [hsubEq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub bU bV] with x hx
    simp only [Pi.sub_apply] at hx
    rw [hx]
  have hpoint : (fun x => qP x + qM x) = (fun x => 2 * qU x + 2 * qV x) := by
    funext x
    simp only [qP, qM, qU, qV, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have hleft : (∫ x, qP x + qM x ∂μ.restrict Ω) = (∫ x, qP x ∂μ.restrict Ω) + (∫ x, qM x ∂μ.restrict Ω) := by
    convert! integral_add hQP hQM using 1
  have hright : (∫ x, 2 * qU x + 2 * qV x ∂μ.restrict Ω) =
      2 * (∫ x, qU x ∂μ.restrict Ω) + 2 * (∫ x, qV x ∂μ.restrict Ω) := by
    have hi : (∫ x, 2 * qU x + 2 * qV x ∂μ.restrict Ω) =
        (∫ x, 2 * qU x ∂μ.restrict Ω) + (∫ x, 2 * qV x ∂μ.restrict Ω) := by
      convert! integral_add (hQU.const_mul 2) (hQV.const_mul 2) using 1
    rw [hi, integral_const_mul, integral_const_mul]
  have hi := congrArg (fun f : E → ℝ => ∫ x, f x ∂μ.restrict Ω) hpoint
  rw [hleft, hright] at hi
  rw [hplusCost, hminusCost]
  exact hi

end WeightedCalderon.SingularRecovery

end
