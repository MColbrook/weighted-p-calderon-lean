module

public import CappedWeightedLoadBound

/-!
# One actual capped scalar-load budget before every interior subdomain

The true compact smooth logarithmic-weight jet budget and fixed gradient
cap give one nonnegative scalar forcing constant before every bounded
subdomain, every epsilon/L and every actual H2 state. Native L2 load
classes and literal representatives are then genuinely constructed on
that subdomain. This records the actual quantifier uniformity needed by
shrinking-ball iteration, rather than choosing an untracked constant for
each radius. It strengthens the existing weighted-load construction by
moving only its genuine domain-independent bounds before the domain.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem exists_domain_uniform_capped_weighted_Hessian_load {n : ℕ}
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) (N : ℝ) (hN : 0 ≤ N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {V : Set (EuclideanSpace ℝ (Fin n))}, Bornology.IsBounded V → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      ∀ W : WkpSpaceOn n 2 2 V,
      (∀ᵐ x ∂domainMeasure n V,
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ N) →
      ∃ f : Fin n → DerivLp n 2 V,
        (∀ k, (f k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          fun x => Real.exp (b x) * ⟪cappedRegularizedFlux p 1 ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
            fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ) ∧
        (∀ k, ∀ᵐ x ∂domainMeasure n V, ‖f k x‖ ≤ M) := by
  obtain ⟨B0,B1,B2,hB0,hB1,hB2,hbounds⟩ := exists_actual_log_weight_jet_bounds b hb hbc
  let P := (1+N^2)^|(p-2)/2| * N^min 1 (p-1)
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hN _)
  let M := Real.exp B0 * P * B2
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (Real.exp_pos _).le hP) hB2
  refine ⟨M,hM,?_⟩
  intro V hVb ε hε hε1 L hL W hcap
  letI : IsFiniteMeasure (domainMeasure n V) := ⟨by
    simpa only [domainMeasure,Measure.restrict_apply_univ] using hVb.measure_lt_top (μ := volume)⟩
  have hg1 : ContDiff ℝ 1 (gradient b) := (PDE.Analysis.contDiff_top_gradient hb).of_le (by simp)
  let load (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :=
    Real.exp (b x) * ⟪cappedRegularizedFlux p 1 ε L
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
      fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ
  have hmeas k : AEStronglyMeasurable (load k) (domainMeasure n V) := by
    have hflux := (cappedRegularizedFlux_contDiff p 1 ε L hε (by linarith [hL])).continuous.comp_aestronglyMeasurable
      (Lp.memLp (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))).aestronglyMeasurable
    have hc : AEStronglyMeasurable (fun x => fderiv ℝ (gradient b) x (EuclideanSpace.single k 1))
        (domainMeasure n V) := ((hg1.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin n) => EuclideanSpace.single k (1 : ℝ)))).aestronglyMeasurable
    exact hb.exp.continuous.aestronglyMeasurable.fun_mul (hflux.inner hc)
  have hbound k : ∀ᵐ x ∂domainMeasure n V, ‖load k x‖ ≤ M := by
    filter_upwards [hcap] with x hx
    have hflux : ‖cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)‖ ≤ P := by
      simpa only [abs_one,one_mul,P] using cappedRegularizedFlux_uniform_norm_bound p 1 ε L hp hε hε1 hL _ N hN hx
    have he : Real.exp (b x) ≤ Real.exp B0 := Real.exp_le_exp.mpr ((le_abs_self _).trans (hbounds x).1)
    have heknorm : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    have hh : ‖fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)‖ ≤ B2 := by
      have hh := (fderiv ℝ (gradient b) x).le_opNorm (EuclideanSpace.single k 1)
      rw [heknorm,mul_one] at hh
      exact hh.trans (hbounds x).2.2
    dsimp only [load]
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact ((mul_le_mul he (norm_inner_le_norm _ _) (norm_nonneg _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hflux hh (norm_nonneg _) hP) (Real.exp_pos _).le)).trans_eq (by dsimp only [M]; ring)
  have hmem k : MemLp (load k) 2 (domainMeasure n V) := MemLp.of_bound (hmeas k) M (hbound k)
  let f (k : Fin n) : DerivLp n 2 V := (hmem k).toLp (load k)
  refine ⟨f,fun k => (hmem k).coeFn_toLp,fun k => ?_⟩
  filter_upwards [(hmem k).coeFn_toLp,hbound k] with x hx hbnd
  simpa only [f,hx] using hbnd

end WeightedCalderon.CriticalRegularity
