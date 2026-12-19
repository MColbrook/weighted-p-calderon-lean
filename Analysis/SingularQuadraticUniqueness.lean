module

public import SingularQuadraticMinimum
public import QuadraticDensity

/-! Uniqueness of the actual finite-energy affine Sobolev quadratic minimiser.
The midpoint belongs to the actual finite-energy class. The exact quadratic
identity forces zero difference energy, actual pointwise positivity forces
identical gradients, and proved Poincare forces identical zero-trace elements.
No fixed-background C1 or uniform ellipticity premise is used. -/

@[expose] public section

set_option maxHeartbeats 1500000

noncomputable section

namespace WeightedCalderon.SingularRecovery

open EllipticPdes Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

set_option backward.isDefEq.respectTransparency false in
theorem quadratic_minimizer_unique (hp : 1 < p) (hΩb : Bornology.IsBounded Ω)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω)) (hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (U V : W1p0 (ENNReal.ofReal p) μ Ω)
    (hU : IsAdmissible γ a G U) (hV : IsAdmissible γ a G V)
    (hUmin : quadraticCost γ a G U = reducedQuadraticCost γ a G)
    (hVmin : quadraticCost γ a G V = reducedQuadraticCost γ a G) : U = V := by
  let bU : Lp E (ENNReal.ofReal p) (μ.restrict Ω) := G + DirichletGraph.vectorGradient U
  let bV : Lp E (ENNReal.ofReal p) (μ.restrict Ω) := G + DirichletGraph.vectorGradient V
  let W : W1p0 (ENNReal.ofReal p) μ Ω := (1 / 2 : ℝ) • (U + V)
  have hmidEq : G + DirichletGraph.vectorGradient W = (1 / 2 : ℝ) • (bU + bV) := by
    dsimp [W, bU, bV]
    rw [map_smul, map_add]
    module
  have hmidAE : (fun x => (G + DirichletGraph.vectorGradient W) x) =ᵐ[μ.restrict Ω]
      (fun x => (1 / 2 : ℝ) • (bU x + bV x)) := by
    rw [hmidEq]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (bU + bV), Lp.coeFn_add bU bV] with x hs ha
    simp only [Pi.smul_apply] at hs
    simp only [Pi.add_apply] at ha
    rw [hs, ha]
  have hγnonneg := hγpos.mono (fun _ hx => hx.le)
  have hsumQ := quadratic_integrable_add p hp γ a bU bV hγm ham
    (Lp.memLp bU).aestronglyMeasurable (Lp.memLp bV).aestronglyMeasurable hγnonneg hU.2 hV.2
  have hmidQ := quadratic_integrable_smul p (1 / 2) γ a (fun x => bU x + bV x) hsumQ
  have hW : IsAdmissible γ a G W := by
    constructor
    · filter_upwards [hmidAE, hU.1, hV.1] with x hx hux hvx hax
      rw [hx, hux hax, hvx hax, add_zero, smul_zero]
    · apply hmidQ.congr
      filter_upwards [hmidAE] with x hx
      rw [hx]
  have hD := quadratic_integrable_sub p hp γ a bU bV hγm ham
    (Lp.memLp bU).aestronglyMeasurable (Lp.memLp bV).aestronglyMeasurable hγnonneg hU.2 hV.2
  let qD : E → ℝ := fun x => ⟪bU x - bV x, fluxDerivative p (γ x) (a x) (bU x - bV x)⟫_ℝ
  have hDnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ qD x := by
    filter_upwards [hγnonneg, hU.1, hV.1] with x hγx hux hvx
    exact quadratic_nonneg_on_critical_zero p (γ x) hp hγx _ _ (fun hax => by rw [hux hax, hvx hax, sub_self])
  have hid : quadraticCost γ a G W = (1 / 2 : ℝ) * (quadraticCost γ a G U + quadraticCost γ a G V) -
      (1 / 4 : ℝ) * (∫ x, qD x ∂μ.restrict Ω) := by
    have hae : (fun x => ⟪(G + DirichletGraph.vectorGradient W) x,
        fluxDerivative p (γ x) (a x) ((G + DirichletGraph.vectorGradient W) x)⟫_ℝ) =ᵐ[μ.restrict Ω]
        (fun x => (1 / 2 : ℝ) * (⟪bU x, fluxDerivative p (γ x) (a x) (bU x)⟫_ℝ +
          ⟪bV x, fluxDerivative p (γ x) (a x) (bV x)⟫_ℝ) - (1 / 4 : ℝ) * qD x) := by
      filter_upwards [hmidAE] with x hx
      rw [hx, quadratic_midpoint_identity]
      dsimp [qD]
      ring
    let qU : E → ℝ := fun x => ⟪bU x, fluxDerivative p (γ x) (a x) (bU x)⟫_ℝ
    let qV : E → ℝ := fun x => ⟪bV x, fluxDerivative p (γ x) (a x) (bV x)⟫_ℝ
    have hQU : Integrable qU (μ.restrict Ω) := hU.2
    have hQV : Integrable qV (μ.restrict Ω) := hV.2
    have hQD : Integrable qD (μ.restrict Ω) := hD
    have hP : Integrable (fun x => (1 / 2 : ℝ) * (qU x + qV x)) (μ.restrict Ω) := by
      convert! (hQU.add hQV).const_mul (1 / 2 : ℝ) using 1
    have hN : Integrable (fun x => (1 / 4 : ℝ) * qD x) (μ.restrict Ω) := hQD.const_mul _
    have hsplit : (∫ x, (1 / 2 : ℝ) * (qU x + qV x) - (1 / 4 : ℝ) * qD x ∂μ.restrict Ω) =
        (∫ x, (1 / 2 : ℝ) * (qU x + qV x) ∂μ.restrict Ω) -
          (∫ x, (1 / 4 : ℝ) * qD x ∂μ.restrict Ω) := by
      convert! integral_sub hP hN using 1
    have hAddInt : (∫ x, qU x + qV x ∂μ.restrict Ω) =
        (∫ x, qU x ∂μ.restrict Ω) + (∫ x, qV x ∂μ.restrict Ω) := by
      convert! integral_add hQU hQV using 1
    unfold quadraticCost
    rw [integral_congr_ae hae]
    change (∫ x, (1 / 2 : ℝ) * (qU x + qV x) - (1 / 4 : ℝ) * qD x ∂μ.restrict Ω) =
      (1 / 2 : ℝ) * ((∫ x, qU x ∂μ.restrict Ω) + (∫ x, qV x ∂μ.restrict Ω)) -
        (1 / 4 : ℝ) * (∫ x, qD x ∂μ.restrict Ω)
    rw [hsplit, integral_const_mul, hAddInt, integral_const_mul]
  have hminW := reducedQuadraticCost_le hp γ a hγnonneg G W hW
  have hDzero : (∫ x, qD x ∂μ.restrict Ω) = 0 := by
    rw [hid, hUmin, hVmin] at hminW
    have hn := integral_nonneg_of_ae hDnonneg
    linarith
  have hDae := (integral_eq_zero_iff_of_nonneg_ae hDnonneg hD).mp hDzero
  have hgradient : bU = bV := by
    apply Lp.ext
    filter_upwards [hDae, hγpos, hU.1, hV.1] with x hx hγx hux hvx
    by_cases hax : a x = 0
    · rw [hux hax, hvx hax]
    · by_contra hb
      have hpQ := fluxDerivative_positive p (γ x) hp hγx (a x) (bU x - bV x) hax (sub_ne_zero.mpr hb)
      exact (ne_of_gt hpQ) hx
  have hgrad0 : DirichletGraph.vectorGradient (U - V) = 0 := by
    have hUV : DirichletGraph.vectorGradient U = DirichletGraph.vectorGradient V := add_left_cancel hgradient
    rw [map_sub, hUV, sub_self]
  obtain ⟨K, hK, hP⟩ := DirichletGraph.exists_norm_poincare (μ := μ) hp hΩb
  have hnorm := hP (U - V)
  rw [← DirichletGraph.norm_vectorGradient, hgrad0, norm_zero, mul_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))

end WeightedCalderon.SingularRecovery

end
