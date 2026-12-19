module

public import CappedForcingDerivative
public import NativeEquationScaling

/-!
# Actual exponential multiplication on native H1 scalar graphs

A compact smooth logarithm gives a compact smooth exp(b)-1 multiplier.
Adding its actual Sobolev product to the original graph constructs the
literal exp(b) product, even though exp(b) itself is not compactly
supported. The base and first weak derivative identities are proved by
the genuine pinned Leibniz rule and actual Frechet differentiation.
Reuse: PDEAtlas Apache2.0 Sobolev smooth multiplier and Mathlib calculus.
New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem hasCompactSupport_exp_sub_one {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hbc : HasCompactSupport b) :
    HasCompactSupport (fun x => Real.exp (b x)-1) := by
  exact hbc.comp_left (g := fun t : ℝ => Real.exp t-1) (by simp)

theorem partialDeriv_exp_sub_one {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.partialDeriv i (fun y => Real.exp (b y)-1) x=Real.exp (b x)*PDE.partialDeriv i b x := by
  have hd := ((Real.hasDerivAt_exp (b x)).comp_hasFDerivAt x
    ((hb.differentiable (by simp)) x).hasFDerivAt).sub_const (1 : ℝ)
  change HasFDerivAt (fun y => Real.exp (b y)-1) _ x at hd
  rw [PDE.partialDeriv,hd.fderiv]
  simp only [PDE.partialDeriv,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]

def nativeExponentialState {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω) : WkpSpaceOn n 1 2 Ω :=
  U+WeakProblem.compactScalarSobolevMultiplier ⟨Ω,hΩ⟩ (2 : ENNReal)
    (fun x => Real.exp (b x)-1) (hb.exp.sub contDiff_const)
    (hasCompactSupport_exp_sub_one b hbc) U

theorem nativeExponentialState_base_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω) :
    (wkpBaseCoordinateCLM (nativeExponentialState hΩ b hb hbc U) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => Real.exp (b x)*wkpBaseCoordinateCLM U x := by
  unfold nativeExponentialState
  rw [map_add]
  filter_upwards [Lp.coeFn_add (wkpBaseCoordinateCLM U)
      (wkpBaseCoordinateCLM (WeakProblem.compactScalarSobolevMultiplier ⟨Ω,hΩ⟩ (2 : ENNReal)
        (fun x => Real.exp (b x)-1) (hb.exp.sub contDiff_const) (hasCompactSupport_exp_sub_one b hbc) U)),
    WeakProblem.compactScalarSobolevMultiplier_base_ae ⟨Ω,hΩ⟩ (2 : ENNReal)
      (fun x => Real.exp (b x)-1) (hb.exp.sub contDiff_const) (hasCompactSupport_exp_sub_one b hbc) U]
    with x hx hmul
  rw [hx]
  simp only [Pi.add_apply,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] at hmul ⊢
  rw [hmul]
  ring

theorem nativeExponentialState_first_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω) (i : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n i) (nativeExponentialState hΩ b hb hbc U) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] fun x =>
      Real.exp (b x)*(wkpCoordinateCLM (singleDerivIndex n i) U x+
        PDE.partialDeriv i b x*wkpBaseCoordinateCLM U x) := by
  unfold nativeExponentialState
  rw [map_add]
  filter_upwards [Lp.coeFn_add (wkpCoordinateCLM (singleDerivIndex n i) U)
      (wkpCoordinateCLM (singleDerivIndex n i)
        (WeakProblem.compactScalarSobolevMultiplier ⟨Ω,hΩ⟩ (2 : ENNReal)
          (fun x => Real.exp (b x)-1) (hb.exp.sub contDiff_const) (hasCompactSupport_exp_sub_one b hbc) U)),
    compactScalarSobolevMultiplier_first_ae ⟨Ω,hΩ⟩ (fun x => Real.exp (b x)-1)
      (hb.exp.sub contDiff_const) (hasCompactSupport_exp_sub_one b hbc) U i]
    with x hx hmul
  rw [hx]
  simp only [Pi.add_apply,wkpCoordinateCLM_apply,wkpBaseCoordinateCLM_apply] at hmul ⊢
  rw [hmul,partialDeriv_exp_sub_one b hb i x]
  ring


end WeightedCalderon.CriticalRegularity
