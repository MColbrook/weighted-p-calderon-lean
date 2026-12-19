module

public import NativeNegativeTesting
public import NativePositiveMatrixEnergy
public import NativeFluxPrimitivePairing

/-!
# The actual negative-tail cross term sees the original flux row

The genuine lower-truncation derivative is minus the state derivative on
the true lower set and zero elsewhere. Its actual scalar base vanishes
outside that same set. Hence the cutoff negative-tail matrix cross term
is exactly minus the original state flux paired with the cutoff tail.
This is a proved L2 identity, without ellipticity, norm estimates, a
classical unknown, or a supplied truncated PDE. It is the exact step
needed before transferring derivatives onto the genuine flux primitive.
Reuse: pinned L2 multiplier pairing and the actual Sobolev truncation
chain rule. New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem native_negative_tail_matrix_cross_eq_original_flux {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (u : WkpSpaceOn n 1 2 Ω) (k : ℝ)
    (q : DerivLp n ∞ Ω) (d : Fin n → DerivLp n ∞ Ω) :
    nativeMatrixBilinear A
      (fun j => q • wkpCoordinateCLM (singleDerivIndex n j) (nativeLowerTruncation u k))
      (fun i => d i • wkpBaseCoordinateCLM (nativeLowerTruncation u k)) =
      -(∑ i : Fin n,⟪(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u),
        q • (d i • wkpBaseCoordinateCLM (nativeLowerTruncation u k))⟫_ℝ) := by
  let T := nativeLowerTruncation u k
  let t := wkpBaseCoordinateCLM T
  let dt (j : Fin n) := wkpCoordinateCLM (singleDerivIndex n j) T
  let du (j : Fin n) := wkpCoordinateCLM (singleDerivIndex n j) u
  have hentry (i j : Fin n) :
      ⟪multiplicationCoefficientOperator A i j (q • dt j),d i • t⟫_ℝ =
        -⟪A i j • du j,q • (d i • t)⟫_ℝ := by
    change ⟪A i j • (q • dt j),d i • t⟫_ℝ = -⟪A i j • du j,q • (d i • t)⟫_ℝ
    rw [L2.inner_def,L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal)) (A i j) (q • dt j),
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) q (dt j),
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) (d i) t,
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) (A i j) (du j),
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) q (d i • t),
      nativeLowerTruncation_base_ae u k,nativeLowerTruncation_derivative_ae u k j]
      with x hA hq hd hAu hqd ht hdt
    simp only [RCLike.inner_apply,conj_trivial]
    change dt j x=(if wkpBaseCoordinateCLM u x < k then -du j x else 0) at hdt
    change t x=max (k-wkpBaseCoordinateCLM u x) 0 at ht
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at hA hq hd hAu hqd
    rw [hA,hq,hd,hAu,hqd,hd]
    by_cases hx : wkpBaseCoordinateCLM u x < k
    · rw [hdt,if_pos hx]
      ring
    · have htz : t x=0 := ht.trans (max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)))
      rw [htz,hdt,if_neg hx]
      ring
  change nativeMatrixBilinear A (fun j => q • dt j) (fun i => d i • t)=
    -(∑ i : Fin n,⟪(∑ j : Fin n,A i j • du j),q • (d i • t)⟫_ℝ)
  unfold nativeMatrixBilinear
  simp_rw [hentry]
  simp only [sum_inner,Finset.sum_neg_distrib]


end WeightedCalderon.CriticalRegularity
