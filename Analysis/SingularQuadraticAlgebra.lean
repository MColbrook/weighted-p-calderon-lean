module

public import QuadraticDensity

/-! Actual linear algebra of affine finite-quadratic-energy Sobolev classes.
Sums and scalar multiples preserve the exact critical constraint and actual
integrability. These closure theorems use the actual tensor square root. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.SingularRecovery

open EllipticPdes Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem isAdmissible_add (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G H : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (U V : W1p0 (ENNReal.ofReal p) μ Ω)
    (hU : IsAdmissible γ a G U) (hV : IsAdmissible γ a H V) :
    IsAdmissible γ a (G + H) (U + V) := by
  let bU := G + DirichletGraph.vectorGradient U
  let bV := H + DirichletGraph.vectorGradient V
  have hsum : (G + H) + DirichletGraph.vectorGradient (U + V) = bU + bV := by
    dsimp [bU, bV]
    rw [map_add]
    abel
  have hae : (fun x => ((G + H) + DirichletGraph.vectorGradient (U + V)) x) =ᵐ[μ.restrict Ω]
      (fun x => bU x + bV x) := by
    rw [hsum]
    exact Lp.coeFn_add bU bV
  constructor
  · filter_upwards [hae, hU.1, hV.1] with x hx hux hvx hax
    rw [hx, hux hax, hvx hax, add_zero]
  · have hi := quadratic_integrable_add p hp γ a bU bV hγm ham
      (Lp.memLp bU).aestronglyMeasurable (Lp.memLp bV).aestronglyMeasurable hγnonneg hU.2 hV.2
    apply hi.congr
    filter_upwards [hae] with x hx
    rw [hx]

theorem isAdmissible_smul (s : ℝ) (γ : E → ℝ) (a : E → E)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) (hV : IsAdmissible γ a G V) :
    IsAdmissible γ a (s • G) (s • V) := by
  let bV := G + DirichletGraph.vectorGradient V
  have hscalar : s • G + DirichletGraph.vectorGradient (s • V) = s • bV := by
    dsimp [bV]
    rw [map_smul, smul_add]
  have hae : (fun x => (s • G + DirichletGraph.vectorGradient (s • V)) x) =ᵐ[μ.restrict Ω]
      (fun x => s • bV x) := by
    rw [hscalar]
    exact Lp.coeFn_smul s bV
  constructor
  · filter_upwards [hae, hV.1] with x hx hvx hax
    rw [hx, hvx hax, smul_zero]
  · apply (quadratic_integrable_smul p s γ a bV hV.2).congr
    filter_upwards [hae] with x hx
    rw [hx]

theorem quadraticCost_smul (s : ℝ) (γ : E → ℝ) (a : E → E)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) :
    quadraticCost γ a (s • G) (s • V) = s ^ 2 * quadraticCost γ a G V := by
  let bV := G + DirichletGraph.vectorGradient V
  have hscalar : s • G + DirichletGraph.vectorGradient (s • V) = s • bV := by
    dsimp [bV]
    rw [map_smul, smul_add]
  unfold quadraticCost
  rw [hscalar, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul s bV] with x hx
  simp only [Pi.smul_apply] at hx
  rw [hx, map_smul, real_inner_smul_left, inner_smul_right]
  ring

end WeightedCalderon.SingularRecovery

end
