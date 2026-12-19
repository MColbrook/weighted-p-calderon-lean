module
public import WeightedCappedFluxL2
public import CappedWeightedLinearization

/-! The actual weighted capped ALL-H10 weak law restricts to every genuine
native restriction graph on an open subdomain. Actual L2 flux classes, native
zero extension and true derivative restriction prove the local law.
No local PDE certificate or gradient representative is supplied.
Codex AI; attributed pinned PDEAtlas zero-extension/duality and the existing
CappedWeightedLinearization restriction proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem actual_weighted_capped_weak_equation_restrict
    {n : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hsub : V ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
        ∂domainMeasure n Ω)=0)
    (W : WkpSpaceOn n 1 2 V)
    (hW : W=restrictCLM hV.measurableSet hsub U) :
    ∀ v : H10SpaceOn n V,
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L W v x
        ∂domainMeasure n V)=0 := by
  obtain ⟨q,hq,hqWeak⟩ := exists_actual_weighted_capped_zero_flux_equation
    p ε L hp hε hL b hb hbc U hweak
  obtain ⟨qV,hqV,hPairV⟩ := exists_actual_weighted_capped_full_flux_L2
    p ε L hp hε hL b hb hbc W
  have hgrad : (wkpGradientCLM W : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV.measurableSet hsub U
  have hRestrict (i : Fin n) : qV i=restrictDerivLp hsub (q i) := by
    apply Lp.ext
    filter_upwards [hqV,hgrad,ae_mono (domainMeasure_le hsub) hq,
      restrictDerivLp_apply_ae hsub (q i)] with x hx hdx hqx hrx
    rw [hx i,hdx,←hqx i,hrx]
  intro v
  rw [←hPairV v]
  let vΩ := ZeroTrace.zeroExtendH10ToSuperset hV hΩ hsub v
  calc
    _ = ∑ i,⟪q i,derivCoordCLM i vΩ⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hRestrict i]
      exact (ZeroTrace.inner_zeroExtendH10ToSuperset_coordinate_eq_inner_restrict
        hV hΩ hsub (q i) v (singleDerivIndex n i)).symm
    _ = 0 := by simpa only [inner_zero_left] using hqWeak vΩ

end WeightedCalderon.CriticalRegularity
