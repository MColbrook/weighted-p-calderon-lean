module

public import SingularWeightedCompletion
public import SingularQuadraticUniqueness
public import SingularQuadraticParallelogram

/-!
# The actual singular minimum equals the Hilbert projection minimum

An actual finite-energy affine Sobolev minimiser differs from its lift by an
actual finite-energy zero-trace weighted gradient. Its minimality extends to
the closure by continuity of the actual L2 norm. Hilbert projection uniqueness
then identifies the actual minimiser vector, rather than assuming a projection
bridge. The final theorem obtains the minimiser from the proved existence.
-/

@[expose] public section

set_option maxHeartbeats 1500000

noncomputable section

namespace WeightedCalderon.SingularCompletion

open EllipticPdes Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem coeFn_zeroWeightedGradient (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (V : zeroFormSubmodule hp γ a hγm ham hγnonneg) :
    zeroWeightedGradient hp γ a hγm ham hγnonneg V =ᵐ[μ.restrict Ω]
      (fun x => tensorSqrt p (γ x) (a x) (DirichletGraph.vectorGradient V.1 x)) := by
  exact coeFn_quadraticField hp γ a hγm ham hγnonneg (DirichletGraph.vectorGradient V.1)
    (by simpa only [zero_add] using V.2.2)

theorem minimizer_eq_residual (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (hG : SingularRecovery.IsAdmissible γ a G (0 : W1p0 (ENNReal.ofReal p) μ Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) (hV : SingularRecovery.IsAdmissible γ a G V)
    (hmin : SingularRecovery.quadraticCost γ a G V = SingularRecovery.reducedQuadraticCost γ a G) :
    quadraticField hp γ a hγm ham hγnonneg (G + DirichletGraph.vectorGradient V) hV.2 =
      HilbertAffine.residualProjection (weightedGradientClosure hp γ a hγm ham hγnonneg)
        (quadraticField hp γ a hγm ham hγnonneg G (by simpa only [map_zero, add_zero] using hG.2)) := by
  let X := quadraticField hp γ a hγm ham hγnonneg G (by simpa only [map_zero, add_zero] using hG.2)
  let r := quadraticField hp γ a hγm ham hγnonneg (G + DirichletGraph.vectorGradient V) hV.2
  let M := weightedGradientClosure hp γ a hγm ham hγnonneg
  let T := zeroWeightedGradient hp γ a hγm ham hγnonneg
  have hVz : SingularRecovery.IsAdmissible γ a (0 : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) V := by
    simpa only [sub_self, sub_zero] using SingularRecovery.isAdmissible_sub hp γ a hγm ham hγnonneg G G V 0 hV hG
  let Vz : zeroFormSubmodule hp γ a hγm ham hγnonneg := ⟨V, hVz⟩
  have hdiff : r - X = T Vz := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub r X,
      coeFn_quadraticField hp γ a hγm ham hγnonneg (G + DirichletGraph.vectorGradient V) hV.2,
      coeFn_quadraticField hp γ a hγm ham hγnonneg G (by simpa only [map_zero, add_zero] using hG.2),
      coeFn_zeroWeightedGradient hp γ a hγm ham hγnonneg Vz,
      Lp.coeFn_add G (DirichletGraph.vectorGradient V)] with x hs hr hx hz hi
    simp only [Pi.sub_apply] at hs
    simp only [Pi.add_apply] at hi
    rw [hs, hr, hx, hz, hi, map_add, add_sub_cancel_left]
  have hrmem : r - X ∈ M := by
    rw [hdiff]
    exact weightedGradient_mem_closure hp γ a hγm ham hγnonneg Vz
  have hnormr : ‖r‖ ^ 2 = SingularRecovery.quadraticCost γ a G V :=
    norm_quadraticField_sq hp γ a hγm ham hγnonneg _ hV.2
  have htest (W : zeroFormSubmodule hp γ a hγm ham hγnonneg) : ‖r‖ ≤ ‖X + T W‖ := by
    have hW : SingularRecovery.IsAdmissible γ a G W.1 := by
      simpa only [add_zero, zero_add] using SingularRecovery.isAdmissible_add hp γ a hγm ham hγnonneg
        G 0 0 W.1 hG W.2
    have hnormW : ‖X + T W‖ ^ 2 = SingularRecovery.quadraticCost γ a G W.1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add X (T W),
        coeFn_quadraticField hp γ a hγm ham hγnonneg G (by simpa only [map_zero, add_zero] using hG.2),
        coeFn_zeroWeightedGradient hp γ a hγm ham hγnonneg W,
        Lp.coeFn_add G (DirichletGraph.vectorGradient W.1), hγnonneg] with x ho hx hw hi hγx
      simp only [Pi.add_apply] at ho hi
      rw [ho, hx, hw, hi, ← map_add, tensorSqrt_inner p (γ x) hp hγx]
    have hle := SingularRecovery.reducedQuadraticCost_le hp γ a hγnonneg G W.1 hW
    rw [← hmin] at hle
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rwa [hnormr, hnormW]
  have hclosed : IsClosed {z : Lp E 2 (μ.restrict Ω) | ‖r‖ ≤ ‖X + z‖} :=
    isClosed_le continuous_const (continuous_const.add continuous_id).norm
  have hsubset : (LinearMap.range T : Set (Lp E 2 (μ.restrict Ω))) ⊆ {z | ‖r‖ ≤ ‖X + z‖} := by
    rintro z ⟨W, rfl⟩
    exact htest W
  have hclosure := closure_minimal hsubset hclosed
  have hRmem := HilbertAffine.residualProjection_mem M X
  have hleR : ‖r‖ ≤ ‖HilbertAffine.residualProjection M X‖ := by
    have h := hclosure hRmem
    have heq : X + (HilbertAffine.residualProjection M X - X) = HilbertAffine.residualProjection M X := by abel
    change ‖r‖ ≤ ‖X + (HilbertAffine.residualProjection M X - X)‖ at h
    rwa [heq] at h
  have hRle := (HilbertAffine.residualProjection_minimal M X r hrmem).1
  exact (HilbertAffine.residualProjection_minimal M X r hrmem).2.mp (le_antisymm hleR hRle)

theorem reducedQuadraticCost_eq_projection_norm [IsFiniteMeasure (μ.restrict Ω)]
    (c C : ℝ) (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hC : 0 ≤ C) (hΩb : Bornology.IsBounded Ω)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγlo : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (hG : SingularRecovery.IsAdmissible γ a G (0 : W1p0 (ENNReal.ofReal p) μ Ω)) :
    SingularRecovery.reducedQuadraticCost γ a G =
      ‖HilbertAffine.residualProjection
        (weightedGradientClosure hp γ a hγm ha.aestronglyMeasurable (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)))
        (quadraticField hp γ a hγm ha.aestronglyMeasurable (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) G
          (by simpa only [map_zero, add_zero] using hG.2))‖ ^ 2 := by
  have hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  obtain ⟨V, hV, hmin⟩ := SingularRecovery.exists_quadratic_minimizer c C hp hp2 hc hC hΩb γ a hγm hγlo hγhi ha G ⟨0, hG⟩
  have heq := minimizer_eq_residual hp γ a hγm ha.aestronglyMeasurable hγnonneg G hG V hV hmin
  rw [← hmin, ← heq, norm_quadraticField_sq]
  rfl

end WeightedCalderon.SingularCompletion

end
