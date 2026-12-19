module

public import CappedRelativeFluxScale
public import CappedDomainUniformLoad

/-!
# Actual scale-linear normalized scalar loads before all subdomains

The true normalized capped flux bound gives an actual Hessian-b scalar
load cap M*mu, with M chosen before every domain, local amplitude mu,
epsilon/L and H2 unknown. Actual native L2 load classes and their literal
representatives are constructed from genuine measurability and finite
measure. The normalizing constitutive factor remains explicit. No load
class or desired bound certificate is supplied.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem exists_uniform_relative_capped_Hessian_load {n : ℕ}
    (p B : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {V : Set (EuclideanSpace ℝ (Fin n))}, Bornology.IsBounded V →
      ∀ μ ε L : ℝ, 0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ W : WkpSpaceOn n 2 2 V,
      (∀ᵐ x ∂domainMeasure n V,
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ μ) →
      ∃ f : Fin n → DerivLp n 2 V,
        (∀ k, (f k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          fun x => Real.exp (b x)*⟪((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
            fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ) ∧
        (∀ k, ∀ᵐ x ∂domainMeasure n V, ‖f k x‖ ≤ M*μ) := by
  obtain ⟨C,hC,hfluxBound⟩ := exists_uniform_normalized_capped_flux_bound
    (E := EuclideanSpace ℝ (Fin n)) p B hp
  obtain ⟨B0,B1,B2,hB0,hB1,hB2,hbounds⟩ := exists_actual_log_weight_jet_bounds b hb hbc
  let M := Real.exp B0*C*B2
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (Real.exp_pos _).le hC.le) hB2
  refine ⟨M,hM,?_⟩
  intro V hVb μ ε L hμ hμB hε hL W hcap
  letI : IsFiniteMeasure (domainMeasure n V) := ⟨by
    simpa only [domainMeasure,Measure.restrict_apply_univ] using hVb.measure_lt_top (μ := volume)⟩
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hg1 : ContDiff ℝ 1 (gradient b) := (PDE.Analysis.contDiff_top_gradient hb).of_le (by simp)
  let load (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :=
    Real.exp (b x)*⟪((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
      fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ
  have hmeas k : AEStronglyMeasurable (load k) (domainMeasure n V) := by
    have hflux := ((cappedRegularizedFlux_contDiff p 1 ε L hε hLp).continuous.comp_aestronglyMeasurable
      (Lp.memLp (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))).aestronglyMeasurable).const_smul
        (((ε+μ^2)^((p-2)/2))⁻¹)
    have hc : AEStronglyMeasurable (fun x => fderiv ℝ (gradient b) x (EuclideanSpace.single k 1))
        (domainMeasure n V) := ((hg1.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin n) => EuclideanSpace.single k (1 : ℝ)))).aestronglyMeasurable
    exact hb.exp.continuous.aestronglyMeasurable.fun_mul (hflux.inner hc)
  have hbound k : ∀ᵐ x ∂domainMeasure n V, ‖load k x‖ ≤ M*μ := by
    filter_upwards [hcap] with x hx
    have hflux := hfluxBound μ ε L hμ hμB hε hL
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) hx
    have he : Real.exp (b x) ≤ Real.exp B0 := Real.exp_le_exp.mpr ((le_abs_self _).trans (hbounds x).1)
    have heknorm : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    have hh : ‖fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)‖ ≤ B2 := by
      have hh := (fderiv ℝ (gradient b) x).le_opNorm (EuclideanSpace.single k 1)
      rw [heknorm,mul_one] at hh
      exact hh.trans (hbounds x).2.2
    dsimp only [load]
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact ((mul_le_mul he (norm_inner_le_norm _ _) (norm_nonneg _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hflux hh (norm_nonneg _) (mul_nonneg hC.le hμ.le)) (Real.exp_pos _).le)).trans_eq
        (by dsimp only [M]; ring)
  have hmem k : MemLp (load k) 2 (domainMeasure n V) := MemLp.of_bound (hmeas k) (M*μ) (hbound k)
  let f (k : Fin n) : DerivLp n 2 V := (hmem k).toLp (load k)
  refine ⟨f,fun k => (hmem k).coeFn_toLp,fun k => ?_⟩
  filter_upwards [(hmem k).coeFn_toLp,hbound k] with x hx hbnd
  simpa only [f,hx] using hbnd


end WeightedCalderon.CriticalRegularity
