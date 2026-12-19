module

public import NativeNegativeStrip
public import PDE.Analysis.MeasureTheory.Lp.MultiplierPairing

/-!
# Actual positive-strip coercivity uses no global lower eigenvalue

The true derivative of the doubly truncated negative state is supported
in nu<=u<mu. When nu>theta, actual positive-level coefficient matching
identifies the original matrix with the genuine uniform comparison
field there. Outside the strip its true derivative is zero, and actual
nonnegativity of the original quadratic form suffices. The resulting
pointwise estimate compares the actual cutoff strip-gradient squares
with the original full negative-part metric energy.
Author: Codex AI; reuse actual native composition,
multiplier representatives and the literal native ellipticity definition.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem native_negative_strip_coercivity_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (θ ν μ : ℝ) (hθν : θ < ν) (hνμ : ν ≤ μ)
    (A D : Fin n → Fin n → DerivLp n ∞ V) {α : ℝ} (hD : AEUniformlyElliptic D α)
    (hApos : ∀ᵐ x ∂domainMeasure n V, ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i,∑ j,A i j x*ξ j*ξ i)
    (hmatch : ∀ i j, ∀ᵐ x ∂domainMeasure n V,
      0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x → A i j x=D i j x)
    (q : DerivLp n ∞ V) :
    ∀ᵐ x ∂domainMeasure n V,
      α*(∑ i : Fin n,((q • wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ) : DerivLp n 2 V) x)^2) ≤
        ∑ i : Fin n,∑ j : Fin n,A i j x*
          (q • wkpCoordinateCLM (singleDerivIndex n j) (nativeLowerTruncation u μ) : DerivLp n 2 V) x*
          (q • wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ) : DerivLp n 2 V) x := by
  filter_upwards [hD.2,hApos,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hmatch i)),
    native_shifted_base_ae u θ,
    ae_all_iff.mpr (nativeLowerTruncation_derivative_ae u μ),
    ae_all_iff.mpr (nativeNegativeStrip_derivative_ae u ν μ hνμ),
    ae_all_iff.mpr (fun i : Fin n => Lp.coeFn_lpSMul (r := (2 : ENNReal)) q
      (wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ))),
    ae_all_iff.mpr (fun i : Fin n => Lp.coeFn_lpSMul (r := (2 : ENNReal)) q
      (wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ)))]
    with x hDx hAx hmx hshift hLower hStrip hX hY
  let X (i : Fin n) := (q • wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ) : DerivLp n 2 V) x
  let Y (i : Fin n) := (q • wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ) : DerivLp n 2 V) x
  have hXi (i : Fin n) : X i=q x*(if wkpBaseCoordinateCLM u x < μ then
      -wkpCoordinateCLM (singleDerivIndex n i) u x else 0) := by
    have hi := hX i
    change X i=q x*wkpCoordinateCLM (singleDerivIndex n i) (nativeLowerTruncation u μ) x at hi
    exact hi.trans (congrArg (q x * ·) (hLower i))
  have hYi (i : Fin n) : Y i=q x*(if ν ≤ wkpBaseCoordinateCLM u x ∧ wkpBaseCoordinateCLM u x < μ then
      -wkpCoordinateCLM (singleDerivIndex n i) u x else 0) := by
    have hi := hY i
    change Y i=q x*wkpCoordinateCLM (singleDerivIndex n i) (nativeNegativeStrip u ν μ) x at hi
    exact hi.trans (congrArg (q x * ·) (hStrip i))
  change α*(∑ i : Fin n,(Y i)^2) ≤ ∑ i : Fin n,∑ j : Fin n,A i j x*X j*X i
  by_cases hs : ν ≤ wkpBaseCoordinateCLM u x ∧ wkpBaseCoordinateCLM u x < μ
  · have hpos : 0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x := by
      rw [hshift]
      linarith only [hθν,hs.1]
    have hEq (i j : Fin n) : A i j x=D i j x := hmx i j hpos
    have hYX (i : Fin n) : Y i=X i := by rw [hYi i,hXi i,if_pos hs,if_pos hs.2]
    simpa only [hYX,hEq,pow_two] using hDx X
  · have hZero (i : Fin n) : Y i=0 := by rw [hYi i,if_neg hs,mul_zero]
    simp only [hZero,zero_pow (by norm_num : 2 ≠ 0),Finset.sum_const_zero,mul_zero]
    exact hAx X


end WeightedCalderon.CriticalRegularity
