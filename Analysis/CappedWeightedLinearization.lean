module

public import CappedH1FluxForcing
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.WeakGradient

/-!
# Differentiating the actual weighted capped weak solution

The unknown starts in H1. Its local H2 graph, H1 logarithmic forcing, bounded
measurable Hessian coefficients, and genuine linear weak equations for the
first derivatives are constructed. No regularity of an unknown, forcing
certificate, or linearized-equation certificate is a premise.

This is a fixed-epsilon/fixed-cap seed. The ellipticity constants below
retain their actual epsilon and L dependence. The autonomous homogeneous
Holder endpoint is not applied to this inhomogeneous equation.

Reuse: PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, weak flux chain rule,
zero-extension duality, measurable Hessian construction, and actual
linearized weak-equation theorem.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_actual_weighted_capped_linearized_system {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
        (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
        ∂domainMeasure n Ω) = 0) :
    ∃ (W : WkpSpaceOn n 2 2 V) (F : WkpSpaceOn n 1 2 V)
      (B : Fin n → Fin n → DerivLp n ∞ V),
      lowerOrderCLM (by omega : 1 ≤ 2) W =
        restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U ∧
      ((wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x), gradient b x⟫_ℝ) ∧
      (∀ i j, (B i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => jacobianMatrix (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
      (∀ i j, ‖B i j‖ ≤ (cappedUpperConstant p 1 ε L).toNNReal) ∧
      AEUniformlyElliptic B (cappedLowerConstant p 1 ε L) ∧
      ∀ k : Fin n, IsInteriorWeakDivergenceSolution B
        (wkpCoordinateCLM (singleDerivIndex n k) F) (partialDerivCLM k W) := by
  let hsub : V ⊆ Ω := subset_closure.trans hVΩ
  let A := (cappedRegularizedFlux p 1 ε L :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have hA : ContDiff ℝ 1 A := (cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)
  have hLip := cappedRegularizedFlux_lipschitz (E := EuclideanSpace ℝ (Fin n))
    p 1 ε L hp (by norm_num) hε hL
  obtain ⟨f, hf, heq⟩ := exists_unweighted_capped_equation p ε L hp hε hL b hb hbc U hweak
  obtain ⟨K, hK, hreg⟩ := exists_weighted_capped_interior_H2_constant
    hΩ hΩb hV hVc hVΩ p ε L hp hε hL
  obtain ⟨_, W, _, hW, _, _⟩ := hreg b hb hbc U hweak
  have hVb : Bornology.IsBounded V := hΩb.subset hsub
  obtain ⟨Q, F, hQ, _, hF⟩ := exists_capped_H1_flux_and_log_forcing
    hV hVb p ε L hp hε hL b hb hbc W
  have hgrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
        wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV.measurableSet hsub U
  have hF' : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => ⟪A (wkpGradientCLM U x), gradient b x⟫_ℝ := by
    filter_upwards [hF, hgrad] with x hx hgx
    exact hx.trans (congrArg (fun z => ⟪A z, gradient b x⟫_ℝ) hgx)
  obtain ⟨q, hq, hpair⟩ := exists_L2_flux_pairing_of_lipschitz hΩb hLip U
  have hweakq (v : Wkp0SpaceOn n 1 2 Ω) :
      (∑ i, ⟪q i, derivCoordCLM i v⟫_ℝ) = ⟪f, baseCoordCLM v⟫_ℝ := by
    rw [← (hpair v).2, (heq v).2, L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [baseCoordCLM_apply, wkpBaseCoordinateCLM_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  let qV (i : Fin n) : DerivLp n 2 V := restrictDerivLp hsub (q i)
  have hqV : ∀ᵐ x ∂domainMeasure n V,
      A (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) = Lp.euclideanTuple qV x := by
    have hrestrict := ae_all_iff.mpr fun i => restrictDerivLp_apply_ae hsub (q i)
    filter_upwards [hgrad, ae_mono (domainMeasure_le hsub) hq,
      ae_mono (domainMeasure_le hsub) (Lp.euclideanTuple_apply_ae q),
      Lp.euclideanTuple_apply_ae qV, hrestrict] with x hx hqx htuple htupleV hres
    change A (wkpGradientCLM U x) = _ at hqx
    rw [hx, hqx]
    exact PiLp.ext fun i => (htuple i).trans ((hres i).symm.trans (htupleV i).symm)
  have hFres : wkpBaseCoordinateCLM F = restrictDerivLp hsub f := by
    apply Lp.ext
    filter_upwards [hF', restrictDerivLp_apply_ae hsub f,
      ae_mono (domainMeasure_le hsub) hf] with x hx hr hfx
    exact hx.trans (hfx.symm.trans hr.symm)
  have hweakV (v : Wkp0SpaceOn n 1 2 V) :
      (∑ i, ⟪qV i, derivCoordCLM i v⟫_ℝ) = ⟪wkpBaseCoordinateCLM F, baseCoordCLM v⟫_ℝ := by
    let vΩ := ZeroTrace.zeroExtendH10ToSuperset hV hΩ hsub v
    calc
      _ = ∑ i, ⟪q i, derivCoordCLM i vΩ⟫_ℝ := Finset.sum_congr rfl fun i _ =>
        (ZeroTrace.inner_zeroExtendH10ToSuperset_coordinate_eq_inner_restrict
          hV hΩ hsub (q i) v (singleDerivIndex n i)).symm
      _ = ⟪f, baseCoordCLM vΩ⟫_ℝ := hweakq vΩ
      _ = ⟪restrictDerivLp hsub f, baseCoordCLM v⟫_ℝ :=
        ZeroTrace.inner_zeroExtendH10ToSuperset_coordinate_eq_inner_restrict
          hV hΩ hsub f v (baseIndex n 1)
      _ = _ := by rw [hFres]
  have hD : ContDiff ℝ 2 (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (cappedEnergyDensity_contDiff p 1 ε L hε hL).of_le (by simp)
  have hθ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  obtain ⟨B, hBrep, hBbound, hB⟩ :=
    PDE.Elliptic.Regularity.Quasilinear.exists_measurable_linearizedCoefficients_of_gradientDensity
      hD (cappedEnergyDensity_hessian_norm_le p 1 ε L hp (by norm_num) hε hL) hθ
      (fun z ξ => (cappedEnergyHessian_global_bounds p 1 ε L hp (by norm_num) hε hL z ξ).1)
      (Lp.aestronglyMeasurable (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)))
  have hDA : gradient (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ) = A :=
    funext (gradient_cappedEnergyDensity p 1 ε L hε hL)
  simp only [hDA] at hBrep
  refine ⟨W, F, B, hW, hF', hBrep, hBbound, hB, ?_⟩
  intro k
  exact PDE.Elliptic.Regularity.Quasilinear.isInteriorWeakDivergenceSolution_linearized
    hV hVb hA hLip W F qV hqV hweakV EventuallyEq.rfl B hBrep k


end WeightedCalderon.CriticalRegularity
