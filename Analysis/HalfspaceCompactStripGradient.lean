module

public import NativeCompactLowerStripSupport
public import HalfspaceNonsymmetricWindowEnergy
public import FiniteSetL2Load

/-! Genuine cutoff-gradient budget for the actual compact lower strip.
The literal clamp values give the real height k-lo and the true compact
lower-set support. Actual multiplier representatives and cutoff weak rows
give each derivative-cutoff L2 moment and the full cutoff-gradient bound.
There is no H10/trace premise on the normal state, no whole-halfspace
finite-measure assumption, and no desired energy estimate supplied.
Codex AI; attributed native weak product calculus
and genuine finite-supported L2 norm proof by Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem native_compact_lower_strip_derivative_moment {m : ℕ}
    (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo k : ℝ) (hlok : lo ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ tsupport η.toFun →
      wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k)
    (hDT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → ∀ i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i) T x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          -wkpCoordinateCLM (singleDerivIndex (m+1) i) N x else 0)
    (K : ℝ) (hK : 0 ≤ K) (hDη : ∀ i x,|PDE.partialDeriv i η.toFun x| ≤ K)
    (i : Fin (m+1)) :
    ‖(partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i •
      wkpBaseCoordinateCLM T : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2 ≤
        K^2*(k-lo)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (nativeCompactLowerSet N k η) := by
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let E := nativeCompactLowerSet N k η
  let Y : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
  obtain ⟨hE,hμE⟩ := nativeCompactLowerSet_measurable_finite N k η
  obtain ⟨hCap,hZero,_hDZero⟩ := native_compact_lower_strip_height_support N T lo k hlok η hT hDT
  have hy := Lp.coeFn_lpSMul (r := (2 : ENNReal))
    (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i) (wkpBaseCoordinateCLM T)
  have hd := partialTestFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η i
  have hzero : ∀ᵐ x ∂μ0,x ∉ E → Y x=0 := by
    filter_upwards [hy,hd,hZero] with x hym hdm hzm hx
    change Y x=partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i x*
      wkpBaseCoordinateCLM T x at hym
    rw [hym,hdm]
    simp only [PDE.iteratedPartialDeriv]
    by_cases hs : x ∈ tsupport η.toFun
    · rw [hzm hs hx,mul_zero]
    · rw [PDE.partialDeriv_eq_zero_of_notMem_tsupport i hs,zero_mul]
  have hpoint : ∀ᵐ x ∂μ0,‖Y x‖ ≤ K*(k-lo) := by
    filter_upwards [hy,hd,hCap,hzero] with x hym hdm hc hz
    by_cases hx : x ∈ E
    · change Y x=partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i x*
        wkpBaseCoordinateCLM T x at hym
      rw [hym,hdm,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul (hDη i x) (hc hx).2 (abs_nonneg _) hK
    · rw [hz hx,norm_zero]
      positivity
  have hs : (Y : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[μ0] E.indicator Y := by
    filter_upwards [hzero] with x hx
    by_cases h : x ∈ E
    · exact (indicator_of_mem h _).symm
    · rw [indicator_of_notMem h,hx h]
  have hh := L2_supported_norm_sq_le_of_finite μ0 Y E hE hμE
    (K*(k-lo)) (mul_nonneg hK (sub_nonneg.mpr hlok)) hpoint hs
  exact hh.trans_eq (by ring)

theorem native_compact_lower_strip_cutoff_gradient {m : ℕ}
    (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo k : ℝ) (hlok : lo ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ tsupport η.toFun →
      wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k)
    (hDT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → ∀ i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i) T x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          -wkpCoordinateCLM (singleDerivIndex (m+1) i) N x else 0)
    (K : ℝ) (hK : 0 ≤ K) (hDη : ∀ i x,|PDE.partialDeriv i η.toFun x| ≤ K) :
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η;
    ‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      2*(∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2)+
      2*((m+1 : ℕ) : ℝ)*K^2*(k-lo)^2*
        (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (nativeCompactLowerSet N k η) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  have hMoment := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (m+1)) _ =>
    native_compact_lower_strip_derivative_moment N T lo k hlok η hT hDT K hK hDη i)
  have hCut := native_H1_cutoff_gradient_sq_le η T
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hMoment
  dsimp only
  nlinarith only [hMoment,hCut]

end WeightedCalderon.CriticalRegularity
