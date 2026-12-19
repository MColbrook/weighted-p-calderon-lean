module

public import FiniteSupportWeightedPairing
public import NativeCompactLowerStripSupport
public import NativeDerivativeCutoffPairing

/-! Genuine lower-set bounds for BOTH remaining native normal bulk pairings.
Actual compact multipliers and L2 support/restriction calculus retain the
true finite lower-set measure. The first/second cutoff derivatives are
computed from the real smooth test, and the original Q pairing keeps
BOTH its derivative-gradient and second-cutoff tail terms.
No pairing, norm, energy or recurrence estimate is assumed.
Codex AI; attributed native multiplier/L2/finite
support, test Leibniz and finite Hilbert coordinate calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem native_cutoff_derivative_product_second_bound {n : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (K1 K2 : ℝ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hη : ∀ x,|η.toFun x| ≤ 1)
    (hDη : ∀ i x,|PDE.partialDeriv i η.toFun x| ≤ K1)
    (hDDη : ∀ i j x,|PDE.partialDeriv j (PDE.partialDeriv i η.toFun) x| ≤ K2)
    (i j : Fin n) :
    ∀ x,|PDE.partialDeriv j (nativeCutoffDerivativeProduct η i).toFun x| ≤ K1^2+K2 := by
  have heta : ContDiff ℝ ∞ η.toFun := η.contDiff
  have hDi : ContDiff ℝ ∞ (PDE.partialDeriv i η.toFun) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv heta [i]
  intro x
  change |PDE.partialDeriv j (fun y => η.toFun y*PDE.partialDeriv i η.toFun y) x| ≤ _
  rw [PDE.partialDeriv_mul (heta.differentiable (by simp) x) (hDi.differentiable (by simp) x)]
  have h1 := mul_le_mul (hDη j x) (hDη i x) (abs_nonneg _) hK1
  have h2 := mul_le_mul (hη x) (hDDη i j x) (abs_nonneg _) zero_le_one
  have hs := abs_add_le
    (PDE.partialDeriv j η.toFun x*PDE.partialDeriv i η.toFun x)
    (η.toFun x*PDE.partialDeriv j (PDE.partialDeriv i η.toFun) x)
  simp only [abs_mul] at hs
  nlinarith only [h1,h2,hs]

theorem native_normal_bulk_pairings_finite_lower_set {m : ℕ}
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (Q G : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ (⊤ : ENNReal))
    (CQ CG H K1 K2 : ℝ) (hCQ : 0 ≤ CQ) (hCG : 0 ≤ CG) (hH : 0 ≤ H)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hη : ∀ x,|η.toFun x| ≤ 1)
    (hDη : ∀ i x,|PDE.partialDeriv i η.toFun x| ≤ K1)
    (hDDη : ∀ i j x,|PDE.partialDeriv j (PDE.partialDeriv i η.toFun) x| ≤ K2)
    (hQ : ∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ E → ‖Q i x‖ ≤ CQ)
    (hG : ∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ E → ‖G i x‖ ≤ CG)
    (hTcap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ E → ‖wkpBaseCoordinateCLM T x‖ ≤ H)
    (hTzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ tsupport η.toFun → x ∉ E → wkpBaseCoordinateCLM T x=0)
    (hDTzero : ∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      η.toFun x ≠ 0 → x ∉ E → wkpCoordinateCLM (singleDerivIndex (m+1) i) T x=0) :
    let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let q2 : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop (squaredCutoff η)
    let Y : PiLp 2 (fun _ : Fin (m+1) => DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :=
      WithLp.toLp 2 (fun i => q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T);
    |∑ i,⟪G i,q2 • wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ| ≤
      ((m+1 : ℕ) : ℝ)*CG*Real.sqrt (μ0.real E)*‖Y‖ ∧
    |∑ i,⟪Q i,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) •
      wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
      partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i)
        (Fin.last m) • wkpBaseCoordinateCLM T⟫_ℝ| ≤
      ((m+1 : ℕ) : ℝ)*(CQ*K1*Real.sqrt (μ0.real E)*‖Y‖+CQ*(K1^2+K2)*H*μ0.real E) := by
  classical
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
  let DT := fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) T
  let Y : PiLp 2 (fun _ : Fin (m+1) => DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :=
    WithLp.toLp 2 (fun i => q • DT i)
  have hYi (i : Fin (m+1)) : ‖q • DT i‖ ≤ ‖Y‖ := PiLp.norm_apply_le Y i
  have hSupport (i : Fin (m+1)) : ∀ᵐ x ∂μ0,x ∉ E →
      (q • DT i : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) x=0 := by
    filter_upwards [hDTzero i,testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η,
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) q (DT i)] with x hd hq hm
    intro hx
    change (q • DT i : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) x=q x*DT i x at hm
    have hqx : q x=η.toFun x := hq
    rw [hm,hqx]
    by_cases hz : η.toFun x=0
    · rw [hz,zero_mul]
    · rw [show DT i x=0 from hd hz hx,mul_zero]
  have hqCap : ∀ᵐ x ∂μ0,x ∈ E → ‖q x‖ ≤ 1 := by
    filter_upwards [testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η] with x hx
    intro _h
    rw [hx,Real.norm_eq_abs]
    exact hη x
  have hGpair (i : Fin (m+1)) :
      |⟪G i,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) • DT i⟫_ℝ| ≤
        CG*Real.sqrt (μ0.real E)*‖Y‖ := by
    have heq : testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) • DT i=q • (q • DT i) := by
      change testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (TestFunction.mul η η) • DT i=_
      rw [testFunctionLpTop_mul,← lpSMul_top_top_two_assoc]
    rw [heq]
    have hh := real_L2_weighted_abs_pair_finite_support μ0 (G i) (q • DT i) q E hE hμE
      CG 1 hCG zero_le_one (hG i) hqCap (hSupport i)
    simp only [mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hYi i) (by positivity))
  have hQpair (i : Fin (m+1)) :
      |⟪Q i,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) • DT (Fin.last m)+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i)
          (Fin.last m) • wkpBaseCoordinateCLM T⟫_ℝ| ≤
        CQ*K1*Real.sqrt (μ0.real E)*‖Y‖+CQ*(K1^2+K2)*H*μ0.real E := by
    let d := partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i
    let e := partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) (Fin.last m)
    have hdCap : ∀ᵐ x ∂μ0,x ∈ E → ‖d x‖ ≤ K1 := by
      filter_upwards [partialTestFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η i] with x hx
      intro _h
      rw [hx,Real.norm_eq_abs]
      exact hDη i x
    have heCap : ∀ᵐ x ∂μ0,x ∈ E → ‖e x‖ ≤ K1^2+K2 := by
      filter_upwards [partialTestFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1))
        (nativeCutoffDerivativeProduct η i) (Fin.last m)] with x hx
      intro _h
      rw [hx,Real.norm_eq_abs]
      exact native_cutoff_derivative_product_second_bound η K1 K2 hK1 hK2 hη hDη hDDη i (Fin.last m) x
    have heZero : ∀ᵐ x ∂μ0,x ∉ E → e x*Q i x*wkpBaseCoordinateCLM T x=0 := by
      filter_upwards [hTzero,partialTestFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1))
        (nativeCutoffDerivativeProduct η i) (Fin.last m)] with x ht he
      intro hx
      rw [he]
      simp only [PDE.iteratedPartialDeriv]
      by_cases hs : x ∈ tsupport η.toFun
      · rw [ht hs hx,mul_zero]
      · have hse : x ∉ tsupport (nativeCutoffDerivativeProduct η i).toFun :=
          fun hh => hs (nativeCutoffDerivativeProduct_tsupport η i hh)
        rw [PDE.partialDeriv_eq_zero_of_notMem_tsupport (Fin.last m) hse,zero_mul,zero_mul]
    have hfirst := real_L2_weighted_abs_pair_finite_support μ0 (Q i) (q • DT (Fin.last m)) d E hE hμE
      CQ K1 hCQ hK1 (hQ i) hdCap (hSupport (Fin.last m))
    have hsecond := real_L2_weighted_abs_pair_finite_product_support μ0 (Q i) (wkpBaseCoordinateCLM T) e E hE hμE
      CQ (K1^2+K2) H hCQ (by positivity) hH (hQ i) heCap hTcap heZero
    have heq : testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) • DT (Fin.last m)=
        d • (q • DT (Fin.last m)) := by
      rw [nativeCutoffDerivativeProduct_LpTop,← lpSMul_top_top_two_assoc]
      exact lpSMul_top_top_two_comm q d (DT (Fin.last m))
    rw [heq,inner_add_right]
    have hh := (abs_add_le _ _).trans (add_le_add hfirst hsecond)
    have hn := mul_le_mul_of_nonneg_left (hYi (Fin.last m))
      (by positivity : 0 ≤ CQ*K1*Real.sqrt (μ0.real E))
    exact hh.trans (by linarith only [hn])
  dsimp only
  constructor
  · calc
      _ ≤ ∑ i,|⟪G i,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) • DT i⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (m+1),CG*Real.sqrt (μ0.real E)*‖Y‖ :=
        Finset.sum_le_sum (fun i _ => hGpair i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  · calc
      _ ≤ ∑ i,|⟪Q i,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) • DT (Fin.last m)+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i)
          (Fin.last m) • wkpBaseCoordinateCLM T⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (m+1),(CQ*K1*Real.sqrt (μ0.real E)*‖Y‖+CQ*(K1^2+K2)*H*μ0.real E) :=
        Finset.sum_le_sum (fun i _ => hQpair i)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rfl

end WeightedCalderon.CriticalRegularity
