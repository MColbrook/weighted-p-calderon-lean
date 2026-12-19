module
public import CappedH1FluxForcing
public import NativeSmoothMultiplierOnBounded
public import CappedPositiveTest

/-! The ACTUAL weighted capped flux has genuine native H1 component graphs,
with EVERY true derivative split into the tensor-gradient term and a FIRST-log-
derivative divergence-load term. No Hessian-log estimate is used or assumed.
The unknown is an actual native H2 graph; source H1->H2 is provided upstream.
PDEAtlas's true weak flux chain rule and the actual smooth multiplier Leibniz
rule construct the graphs. Codex AI; attributed PDEAtlas and Analytic AI reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem actual_partial_exp_log
    {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.partialDeriv k (fun y => Real.exp (b y)) x =
      Real.exp (b x)*gradient b x k := by
  have hGradient : gradient (fun y => Real.exp (b y)) x =
      Real.exp (b x) • gradient b x := by
    simpa using gradient_exp_mul b (fun _ => (1 : ℝ))
      (hb.differentiable (by simp)) (differentiable_const (1 : ℝ)) x
  rw [←PDE.gradient_apply_eq_partialDeriv,hGradient]
  rfl

theorem exists_actual_capped_weighted_H1_flux
    {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (W : WkpSpaceOn n 2 2 V) :
    ∃ R : Fin n → WkpSpaceOn n 1 2 V,
      (∀ i,(wkpBaseCoordinateCLM (R i) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n V] fun x =>
          Real.exp (b x)*cappedRegularizedFlux p 1 ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      ∀ i k,(wkpCoordinateCLM (singleDerivIndex n k) (R i) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V] fun x =>
        Real.exp (b x)*
          (fderiv ℝ (cappedRegularizedFlux p 1 ε L)
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (wkpGradientCLM (partialDerivCLM k W) x) i+
          gradient b x k*cappedRegularizedFlux p 1 ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) := by
  have hA : ContDiff ℝ 1 (cappedRegularizedFlux p 1 ε L :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)
  obtain ⟨Q,hQ,hDQ⟩ := PDE.Elliptic.Regularity.Quasilinear.exists_H1_linearizedFlux
    hV hVb hA (cappedRegularizedFlux_lipschitz p 1 ε L hp (by norm_num) hε hL) W
  have hBuild (i : Fin n) := exists_native_H1_smooth_multiplier_on_bounded
    hV hVb (fun x => Real.exp (b x)) hb.exp (Q i)
  choose R hR hDR using hBuild
  refine ⟨R,?_,?_⟩
  · intro i
    filter_upwards [hR i,hQ] with x hx hqx
    exact hx.trans (by rw [hqx i])
  · intro i k
    filter_upwards [hDR i k,hQ,hDQ] with x hx hqx hdqx
    rw [hx,actual_partial_exp_log b hb k x,hqx i,hdqx i k]
    ring

end WeightedCalderon.CriticalRegularity
