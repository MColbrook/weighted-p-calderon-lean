module
public import NativeDivergenceFreeFluxDifferentiation
public import CappedWeightedH1Flux
public import WeightedCappedFluxL2
public import CappedWeightedCoefficientGraph
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Coefficients

/-! The TRUE weighted capped weak PDE gives the genuine differentiated ALL-H10
equation with divergence forcing containing ONLY the FIRST logarithmic gradient.
The actual weighted flux is first constructed in H1 and differentiated as a
divergence-free field. Exact actual native L-infinity/L2 coefficient/load rows
identify the tensor part and first-log load for the SAME unknown graph.
No differentiated PDE, Hessian-log bound or load derivative is assumed.
Codex AI; attributed PDEAtlas native forms and actual flux/chain/multiplier proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_capped_weighted_first_log_divergence_equation
    {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (W : WkpSpaceOn n 2 2 V)
    (hWeak : ∀ v : H10SpaceOn n V,
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L
        (lowerOrderCLM (by omega : 1 ≤ 2) W) v x ∂domainMeasure n V) = 0)
    (r : ℝ) (A : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x =>
        (r*Real.exp (b x))*jacobianMatrix (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)
    (F : Fin n → Fin n → DerivLp n 2 V)
    (hF : ∀ k i,(F k i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => Real.exp (b x)*gradient b x k*
        ((r • cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) i)) :
    ∀ (k : Fin n) (v : H10SpaceOn n V),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (partialDerivCLM k W) v =
        -(∑ i,⟪F k i,derivCoordCLM i v⟫_ℝ) := by
  obtain ⟨R,hRBase,hDR⟩ := exists_actual_capped_weighted_H1_flux
    hV hVb p ε L hp hε hL b hb W
  obtain ⟨q,hq,hqWeak⟩ := exists_actual_weighted_capped_zero_flux_equation
    p ε L hp hε hL b hb hbc (lowerOrderCLM (by omega : 1 ≤ 2) W) hWeak
  have hRq (i : Fin n) : wkpBaseCoordinateCLM (R i) = q i := by
    apply Lp.ext
    filter_upwards [hRBase i,hq] with x hx hqx
    rw [hx,hqx i]
    rfl
  have hRWeak (v : H10SpaceOn n V) :
      (∑ i,⟪wkpBaseCoordinateCLM (R i),derivCoordCLM i v⟫_ℝ) = 0 := by
    simpa only [hRq,inner_zero_left] using hqWeak v
  have hDWeak := native_divergence_free_H1_flux_derivative_all_tests R hRWeak
  intro k
  let T := fun (i j : Fin n) =>
    (A i j • wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W) : DerivLp n 2 V)
  have hRow (i : Fin n) :
      r • wkpCoordinateCLM (singleDerivIndex n k) (R i) =
        (∑ j,T i j)+F k i := by
    apply Lp.ext
    have hT := ae_all_iff.mpr (fun j =>
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) (A i j)
        (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W)))
    filter_upwards [Lp.coeFn_smul r (wkpCoordinateCLM (singleDerivIndex n k) (R i)),
      hDR i k,ae_all_iff.mpr (hA i),hF k i,hT,
      wkpGradientCLM_apply_ae (partialDerivCLM k W),
      Lp.coeFn_fun_finsetSum Finset.univ (T i),
      Lp.coeFn_add (∑ j,T i j) (F k i)] with x hs hdr hax hfx htx hgrad hsum hadd
    change (r • wkpCoordinateCLM (singleDerivIndex n k) (R i) : DerivLp n 2 V) x = _ at hs
    rw [hs]
    change r * (wkpCoordinateCLM (singleDerivIndex n k) (R i) x) = _
    rw [hdr,hadd]
    simp only [Pi.add_apply]
    rw [hsum,hfx]
    have hTerm (j : Fin n) :
        T i j x = ((r*Real.exp (b x))*jacobianMatrix (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)*
            (wkpGradientCLM (partialDerivCLM k W) x) j := by
      change (A i j • wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W) :
        DerivLp n 2 V) x = _
      rw [htx j]
      simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
      rw [hax j]
      congr 1
      exact (hgrad j).symm
    simp_rw [hTerm]
    rw [←PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul
      ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).differentiable (by simp)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x))]
    change r*(Real.exp (b x)*(_+gradient b x k*_)) =
      (∑ j,((r*Real.exp (b x))*jacobianMatrix (cappedRegularizedFlux p 1 ε L)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)*
          (wkpGradientCLM (partialDerivCLM k W) x) j)+
        Real.exp (b x)*gradient b x k*(r*_ )
    have hSum :
        (∑ j,((r*Real.exp (b x))*jacobianMatrix (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)*
            (wkpGradientCLM (partialDerivCLM k W) x) j) =
        (r*Real.exp (b x))*(∑ j,jacobianMatrix (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j*
            (wkpGradientCLM (partialDerivCLM k W) x) j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hSum]
    ring_nf
    rfl
  intro v
  have hScaled : (∑ i,⟪r • wkpCoordinateCLM (singleDerivIndex n k) (R i),
      derivCoordCLM i v⟫_ℝ) = 0 := by
    simp only [real_inner_smul_left,←Finset.mul_sum,hDWeak k v,mul_zero]
  have hExpanded :
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (partialDerivCLM k W) v+
        (∑ i,⟪F k i,derivCoordCLM i v⟫_ℝ) = 0 := by
    simpa only [hRow,inner_add_left,sum_inner,Finset.sum_add_distrib,
      interiorVariableCoeffForm_apply,multiplicationCoefficientOperator_apply,T] using hScaled
  linarith only [hExpanded]

end WeightedCalderon.CriticalRegularity
