module

public import CappedWeightedLinearization

/-!
# The native linearized form is the literal capped tensor integral

The L-infinity matrix rows are identified with the true Jacobian of the
capped flux. Their genuine bounded multiplication operators construct an
L2 vector field equal a.e. to the actual tensor applied to the weak
gradient. Thus integrability and the literal integral pairing are proved,
without assuming pointwise regularity of an unknown.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem capped_tensor_integrable_pairing {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Fin n → Fin n → DerivLp n ∞ Ω)
    (hB : ∀ i j, (B i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => jacobianMatrix (cappedRegularizedFlux p 1 ε L) (g x) i j)
    (w : WkpSpaceOn n 1 2 Ω) (v : Wkp0SpaceOn n 1 2 Ω) :
    Integrable (fun x => ⟪cappedRegularizedTensor p 1 ε L (g x)
      (wkpGradientCLM w x), wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
        (domainMeasure n Ω) ∧
      (∫ x, ⟪cappedRegularizedTensor p 1 ε L (g x)
        (wkpGradientCLM w x), wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω) =
        interiorVariableCoeffForm (multiplicationCoefficientOperator B) w v := by
  classical
  let q (i : Fin n) : DerivLp n 2 Ω :=
    ∑ j : Fin n, multiplicationCoefficientOperator B i j
      (wkpCoordinateCLM (singleDerivIndex n j) w)
  let Q := Lp.euclideanTuple q
  have hq : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
      fun x => cappedRegularizedTensor p 1 ε L (g x) (wkpGradientCLM w x) := by
    have hsum := ae_all_iff.mpr fun i : Fin n =>
      Lp.coeFn_fun_finsetSum Finset.univ (fun j => multiplicationCoefficientOperator B i j
        (wkpCoordinateCLM (singleDerivIndex n j) w))
    have hprod := ae_all_iff.mpr fun i : Fin n => ae_all_iff.mpr fun j : Fin n =>
      multiplicationCoefficientOperator_apply_ae B i j (wkpCoordinateCLM (singleDerivIndex n j) w)
    have hrep := ae_all_iff.mpr fun i : Fin n => ae_all_iff.mpr (hB i)
    filter_upwards [Lp.euclideanTuple_apply_ae q, hsum, hprod, hrep,
      wkpGradientCLM_apply_ae w] with x ht hs hp hb hw
    apply PiLp.ext
    intro i
    rw [ht i]
    change (∑ j : Fin n, multiplicationCoefficientOperator B i j
      (wkpCoordinateCLM (singleDerivIndex n j) w)) x = _
    rw [hs i]
    change (∑ j : Fin n, multiplicationCoefficientOperator B i j
      (wkpCoordinateCLM (singleDerivIndex n j) w) x) = _
    have hdiff := (cappedRegularizedFlux_contDiff p 1 ε L hε hL).differentiable (by simp) (g x)
    calc
      _ = ∑ j : Fin n, jacobianMatrix (cappedRegularizedFlux p 1 ε L) (g x) i j *
          (wkpGradientCLM w x) j := by
        apply Finset.sum_congr rfl
        intro j _
        exact (hp i j).trans (congrArg₂ (fun z t : ℝ => z * t) (hb i j) (hw j).symm)
      _ = _ := by
        rw [PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul hdiff, (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL (g x)).fderiv]
  have hform : interiorVariableCoeffForm (multiplicationCoefficientOperator B) w v =
      ⟪Q, wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω)⟫_ℝ := by
    change (∑ i : Fin n, ∑ j : Fin n,
      ⟪multiplicationCoefficientOperator B i j (wkpCoordinateCLM (singleDerivIndex n j) w),
        derivCoordCLM i v⟫_ℝ) =
      ⟪Lp.euclideanTuple q, Lp.euclideanTuple (fun i => derivCoordCLM i v)⟫_ℝ
    rw [Lp.inner_euclideanTuple]
    simp only [q, sum_inner]
  have hdensity : (fun x => ⟪Q x, wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) =ᵐ[
      domainMeasure n Ω] fun x => ⟪cappedRegularizedTensor p 1 ε L (g x)
        (wkpGradientCLM w x), wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
    filter_upwards [hq] with x hx
    rw [hx]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) Q (wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω))).congr hdensity, ?_⟩
  rw [← integral_congr_ae hdensity, ← L2.inner_def, hform]


end WeightedCalderon.CriticalRegularity
