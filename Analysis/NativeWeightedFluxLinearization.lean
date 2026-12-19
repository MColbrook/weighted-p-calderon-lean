module

public import NativeH1FluxDifferentiation
public import NativeSmoothMultiplierOnBounded
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Flux
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.WeakGradient

/-!
# Actual H1 differentiation of a weighted nonlinear flux with divergence load

The true H2 weak graph and a globally C1 Lipschitz flux construct actual
H1 flux coordinates. Genuine smooth multiplication and native weak-flux
commutation differentiate the equation without any C1 hypothesis on the
unknown gradient or flux. The actual matrix rows are identified with the
weighted Jacobian and the resulting native equation has the literal
vector divergence load -(partial_k gamma) J(Du). This is the Schauder
seed for the original noncritical H2 solution. No differentiated equation
or forcing regularity certificate is supplied.
Reuse: PDEAtlas Team Apache-2.0 native weak chain rule and matrix calculus;
Mathlib actual Lp products and Hilbert pairings. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_actual_weighted_H2_linearized_divergence_load {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ 1 J) (K : ℝ≥0) (hLip : LipschitzWith K J)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (W : WkpSpaceOn n 2 2 Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (hA : ∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => γ x*jacobianMatrix J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)
    (hzero : HasZeroWeakDivergenceOn Ω (fun i x =>
      γ x*J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i))
    (k : Fin n) :
    ∃ F : Fin n → DerivLp n 2 Ω,
      (∀ i,(F i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => -(PDE.partialDeriv k γ x)*J
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      ∀ v : Wkp0SpaceOn n 1 2 Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) (partialDerivCLM k W) v=
          ∑ i,⟪F i,derivCoordCLM i v⟫_ℝ := by
  classical
  obtain ⟨Q,hQ,hDQ⟩ := PDE.Elliptic.Regularity.Quasilinear.exists_H1_linearizedFlux hΩ hΩb hJ hLip W
  choose P hP hDP using fun i => exists_native_H1_smooth_multiplier_on_bounded hΩ hΩb γ hγ (Q i)
  have hPRep (i : Fin n) : (wkpBaseCoordinateCLM (P i) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => γ x*J
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i := by
    filter_upwards [hP i,hQ] with x hx hqx
    exact hx.trans (congrArg (fun r : ℝ => γ x*r) (hqx i))
  have hPzero (v : Wkp0SpaceOn n 1 2 Ω) :
      (∑ i,⟪wkpBaseCoordinateCLM (P i),derivCoordCLM i v⟫_ℝ)=0 :=
    hzero.pairing (fun i => wkpBaseCoordinateCLM (P i)) hPRep v
  have hDiff (v : Wkp0SpaceOn n 1 2 Ω) :
      (∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (P i),derivCoordCLM i v⟫_ℝ)=0 :=
    native_H1_zero_weak_pairing_differentiated P hPzero k v
  let S (i : Fin n) : DerivLp n 2 Ω :=
    ∑ j,multiplicationCoefficientOperator A i j (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W))
  have hS (i : Fin n) : (S i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => γ x*fderiv ℝ J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
        (wkpGradientCLM (partialDerivCLM k W) x) i := by
    have hprod := ae_all_iff.mpr fun j => multiplicationCoefficientOperator_apply_ae A i j
      (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W))
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => multiplicationCoefficientOperator A i j
      (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W))),hprod,ae_all_iff.mpr (hA i),
      wkpGradientCLM_apply_ae (partialDerivCLM k W)] with x hsum hp ha hw
    change (∑ j,multiplicationCoefficientOperator A i j
      (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W))) x=_
    rw [hsum]
    calc
      _ = ∑ j,(γ x*jacobianMatrix J
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)*
            (wkpGradientCLM (partialDerivCLM k W) x) j := by
        apply Finset.sum_congr rfl
        intro j _
        exact (hp j).trans (congrArg₂ (fun a b : ℝ => a*b) (ha j) (hw j).symm)
      _ = γ x*(∑ j,jacobianMatrix J
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j*
            (wkpGradientCLM (partialDerivCLM k W) x) j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by
        rw [PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul (hJ.differentiable (by simp) _)]
  let F (i : Fin n) : DerivLp n 2 Ω := S i-wkpCoordinateCLM (singleDerivIndex n k) (P i)
  refine ⟨F,?_,?_⟩
  · intro i
    filter_upwards [Lp.coeFn_sub (S i) (wkpCoordinateCLM (singleDerivIndex n k) (P i)),
      hS i,hDP i k,hQ,hDQ] with x hx hSx hDx hQx hDQx
    change (S i-wkpCoordinateCLM (singleDerivIndex n k) (P i)) x=_
    rw [hx,Pi.sub_apply,hSx,hDx,hQx i,hDQx i k]
    ring
  · intro v
    have hForm : interiorVariableCoeffForm (multiplicationCoefficientOperator A) (partialDerivCLM k W) v=
        ∑ i,⟪S i,derivCoordCLM i v⟫_ℝ := by
      change (∑ i,∑ j,⟪multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W)),derivCoordCLM i v⟫_ℝ)=
          ∑ i,⟪S i,derivCoordCLM i v⟫_ℝ
      simp only [S,sum_inner]
    rw [hForm]
    simp only [F,inner_sub_left,Finset.sum_sub_distrib,hDiff v,sub_zero]


end WeightedCalderon.CriticalRegularity
