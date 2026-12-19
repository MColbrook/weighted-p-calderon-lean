module

public import NativeLipschitzFluxUnweighting
public import CappedJacobianCoefficients

/-! Actual full ORIGINAL weighted capped flux as genuine L2 coordinates.
Only the true H1 state, smooth compact logarithmic weight and positive
fixed caps enter the constructor. Lipschitz zero-preserving capped flux
and the genuine global bound on exp(b) prove actual L2 membership; real
coordinate projections construct every row. The original weighted weak
equation is converted literally into the finite native zero-load pairing.
No flux integrability/representative, H2 state, transformed equation or
unknown gradient bound is supplied. No finite-domain measure is needed.
Reuse attributed actual cap L2/weight calculus, Mathlib true Lp finite
coordinates and Hilbert pairings. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_weighted_capped_full_flux_L2 {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω) :
    ∃ q : Fin n → DerivLp n 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,∀ i,
        q i x=(Real.exp (b x) • cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x)) i) ∧
      (∀ v : H10SpaceOn n Ω,
        (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=
          ∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) := by
  let J := (cappedRegularizedFlux p 1 ε L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have hLip := cappedRegularizedFlux_lipschitz (E := EuclideanSpace ℝ (Fin n))
    p 1 ε L hp (by norm_num) hε hL
  have hJ0 : J 0=0 := by simp only [J,cappedRegularizedFlux,smul_zero]
  have hJmem : MemLp (fun x => J (wkpGradientCLM U x)) 2 (domainMeasure n Ω) :=
    hLip.comp_memLp hJ0 (Lp.memLp _)
  obtain ⟨B,hB⟩ := hb.continuous.bounded_above_of_compact_support hbc
  have hExpBound (x : EuclideanSpace ℝ (Fin n)) : ‖Real.exp (b x)‖ ≤ Real.exp B := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (hB x)
  have hmem : MemLp (fun x => Real.exp (b x) • J (wkpGradientCLM U x)) 2 (domainMeasure n Ω) := by
    apply (hJmem.norm.const_mul (Real.exp B)).mono'
      (hb.exp.continuous.aestronglyMeasurable.smul hJmem.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by
      change ‖Real.exp (b x) • J (wkpGradientCLM U x)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hExpBound x) (norm_nonneg _))
  let Q : Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω) := hmem.toLp _
  let q (i : Fin n) : DerivLp n 2 Ω := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).compLpL 2 _ Q
  have hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] fun x => Real.exp (b x) • J (wkpGradientCLM U x) := hmem.coeFn_toLp
  have hqcoords : ∀ᵐ x ∂domainMeasure n Ω,∀ i,q i x=Q x i :=
    ae_all_iff.mpr (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).coeFn_compLpL Q)
  refine ⟨q,?_,?_⟩
  · filter_upwards [hQ,hqcoords] with x hx hqx i
    rw [hqx i,hx]
  · intro v
    have hTuple : Lp.euclideanTuple q=Q := Lp.euclideanTuple_coordinates Q
    have hpair : (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪Q,wkpGradientCLM v.val⟫_ℝ := by
      rw [← hTuple]
      exact (Lp.inner_euclideanTuple q (fun i => derivCoordCLM i v)).symm
    rw [hpair,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ] with x hx
    rw [hx]
    change ⟪Real.exp (b x) • cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),
      wkpGradientCLM v.val x⟫_ℝ=
        ⟪cappedRegularizedFlux p (Real.exp (b x)) ε L (wkpGradientCLM U x),wkpGradientCLM v.val x⟫_ℝ
    rw [cappedRegularizedFlux_weight p (Real.exp (b x)) ε L]

theorem exists_actual_weighted_capped_zero_flux_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω)=0) :
    ∃ q : Fin n → DerivLp n 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,∀ i,
        q i x=(Real.exp (b x) • cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x)) i) ∧
      ∀ v : H10SpaceOn n Ω,(∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪(0 : DerivLp n 2 Ω),baseCoordCLM v⟫_ℝ := by
  obtain ⟨q,hq,hpair⟩ := exists_actual_weighted_capped_full_flux_L2 p ε L hp hε hL b hb hbc U
  refine ⟨q,hq,?_⟩
  intro v
  rw [hpair v,hweak v,inner_zero_left]

end WeightedCalderon.CriticalRegularity
