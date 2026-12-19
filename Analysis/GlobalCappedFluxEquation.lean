module

public import CappedCompactGradientBudget
public import CappedGradientFluxEquation

/-!
# Actual original flux equation of the global capped-gradient limit

For each true compact smooth test its support has a derived uniform interior
gradient cap. Indicator truncation on that support permits the proved actual
dominated flux-limit theorem; the literal test gradient vanishes outside.
Native H10 embedding supplies every approximating integral equation.
The original limiting compact-test integral is proved integrable and zero
on the complete source domain, without a global gradient bound premise.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem global_capped_gradient_limit_original_flux_equation {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ j, ∀ T : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure n Ω) = 0)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (henergy : ∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ha : AEStronglyMeasurable a (domainMeasure n Ω))
    (halim : ∀ᵐ x ∂domainMeasure n Ω,
      Tendsto (fun j => wkpGradientCLM (U j) x) atTop (𝓝 (a x))) :
    ∀ ψ : TestFunctionOn n Ω,
      Integrable (fun x => ⟪(Real.exp (b x) * ‖a x‖ ^ (p - 2)) • a x, gradient ψ.1.toFun x⟫_ℝ)
        (domainMeasure n Ω) ∧
      (∫ x, ⟪(Real.exp (b x) * ‖a x‖ ^ (p - 2)) • a x, gradient ψ.1.toFun x⟫_ℝ
        ∂domainMeasure n Ω) = 0 := by
  intro ψ
  letI : IsFiniteMeasure (domainMeasure n Ω) := ⟨by
    simpa only [domainMeasure, Measure.restrict_apply_univ] using hΩb.measure_lt_top (μ := volume)⟩
  let K := tsupport ψ.1.toFun
  have hK : IsCompact K := ψ.1.hasCompactSupport
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  obtain ⟨N, hN, hNfamily⟩ := exists_uniform_capped_gradient_budget_on_compact hn hΩ hΩb hΩne
    p hp b hb hbc E0 hE0 K hK ψ.2
  have hcap := hNfamily ε L hε hε1 hL U hweak henergy
  let f := fun j => K.indicator (fun x => wkpGradientCLM (U j) x)
  let v := K.indicator a
  have hf j : AEStronglyMeasurable (f j) (domainMeasure n Ω) :=
    (Lp.memLp (wkpGradientCLM (U j))).aestronglyMeasurable.indicator hKm
  have hv : AEStronglyMeasurable v (domainMeasure n Ω) := ha.indicator hKm
  have hfbnd j : ∀ᵐ x ∂domainMeasure n Ω, ‖f j x‖ ≤ N := by
    filter_upwards [hcap j] with x hx
    by_cases hxK : x ∈ K
    · simpa only [f, indicator_of_mem hxK] using hx hxK
    · simp only [f, indicator_of_notMem hxK, norm_zero]
      exact hN.le
  have hvbnd : ∀ᵐ x ∂domainMeasure n Ω, ‖v x‖ ≤ N := by
    filter_upwards [halim, ae_all_iff.mpr hcap] with x hx hcx
    by_cases hxK : x ∈ K
    · simp only [v, indicator_of_mem hxK]
      exact le_of_tendsto hx.norm (Eventually.of_forall fun j => hcx j hxK)
    · simp only [v, indicator_of_notMem hxK, norm_zero]
      exact hN.le
  have hflim : ∀ᵐ x ∂domainMeasure n Ω, Tendsto (fun j => f j x) atTop (𝓝 (v x)) := by
    filter_upwards [halim] with x hx
    by_cases hxK : x ∈ K
    · simpa only [f, v, indicator_of_mem hxK] using! hx
    · simp only [f, v, indicator_of_notMem hxK]
      exact tendsto_const_nhds
  obtain ⟨B0, _, _, _, hbbound⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  let Γ := Real.exp B0
  have hΓ : 0 ≤ Γ := (Real.exp_pos _).le
  have hγ : AEStronglyMeasurable (fun x => Real.exp (b x)) (domainMeasure n Ω) := hb.exp.continuous.aestronglyMeasurable
  have hΓbound : ∀ᵐ x ∂domainMeasure n Ω, |Real.exp (b x)| ≤ Γ := Eventually.of_forall fun x => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbbound x).1)
  obtain ⟨_, T, _, hT, hboundψ⟩ := smooth_compact_scalar_and_gradient_bounds ψ.1.toFun ψ.1.contDiff ψ.1.hasCompactSupport
  have hw : AEStronglyMeasurable (gradient ψ.1.toFun) (domainMeasure n Ω) :=
    (PDE.Analysis.contDiff_top_gradient ψ.1.contDiff).continuous.aestronglyMeasurable
  have hwbnd : ∀ᵐ x ∂domainMeasure n Ω, ‖gradient ψ.1.toFun x‖ ≤ T := Eventually.of_forall fun x => (hboundψ x).2
  have hwzero (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ K) : gradient ψ.1.toFun x = 0 := by
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  have heqf j : (fun x => ⟪cappedRegularizedFlux p (Real.exp (b x)) (ε j) (L j) (f j x), gradient ψ.1.toFun x⟫_ℝ) =
      (fun x => ⟪cappedRegularizedFlux p (Real.exp (b x)) (ε j) (L j) (wkpGradientCLM (U j) x), gradient ψ.1.toFun x⟫_ℝ) := by
    funext x
    by_cases hxK : x ∈ K
    · simp only [f, indicator_of_mem hxK]
    · simp only [hwzero x hxK, inner_zero_right]
  have heqv : (fun x => ⟪(Real.exp (b x) * ‖v x‖ ^ (p - 2)) • v x, gradient ψ.1.toFun x⟫_ℝ) =
      (fun x => ⟪(Real.exp (b x) * ‖a x‖ ^ (p - 2)) • a x, gradient ψ.1.toFun x⟫_ℝ) := by
    funext x
    by_cases hxK : x ∈ K
    · simp only [v, indicator_of_mem hxK]
    · simp only [hwzero x hxK, inner_zero_right]
  have hi := original_flux_pair_integrable_of_bounds (domainMeasure n Ω) p hp (fun x => Real.exp (b x))
    v (gradient ψ.1.toFun) hγ hv hw Γ N T hΓ hN.le hΓbound hvbnd hwbnd
  have hlim := tendsto_integral_capped_flux_pair (domainMeasure n Ω) p hp (fun x => Real.exp (b x)) hγ
    ε L f v (gradient ψ.1.toFun) hf hw hε hε1 hL hεlim hLlim Γ N T hΓ hN.le hT hΓbound hfbnd hwbnd hflim
  have hzero j : (∫ x, ⟪cappedRegularizedFlux p (Real.exp (b x)) (ε j) (L j) (f j x), gradient ψ.1.toFun x⟫_ℝ
      ∂domainMeasure n Ω) = 0 := by
    rw [heqf j]
    exact (native_capped_compact_weak_pair (Subset.refl Ω) p (fun x => Real.exp (b x)) (ε j) (L j) (U j) (hweak j) ψ).2
  have hlim0 : Tendsto (fun j => ∫ x,
      ⟪cappedRegularizedFlux p (Real.exp (b x)) (ε j) (L j) (f j x), gradient ψ.1.toFun x⟫_ℝ
      ∂domainMeasure n Ω) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hzero] using tendsto_const_nhds (x := (0 : ℝ))
  rw [heqv] at hi hlim
  exact ⟨hi, tendsto_nhds_unique hlim hlim0⟩


end WeightedCalderon.CriticalRegularity
