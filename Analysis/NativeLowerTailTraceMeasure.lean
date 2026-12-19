module

public import NativeHalfspaceTestProducts
public import PDE.FDeriv.PartialDeriv.Support

/-! Genuine finite-lower-set bounds for actual completed tail trace moments.
Two-H1 normal Green, actual compact native test rows and real L2
restriction estimates retain sqrt(measure E) times the weighted normal
weak gradient and measure E times the actual tail height. The ambient
halfspace may have infinite measure. Only the displayed real finite
cutoff/lower support set is measured. No trace or energy bound is assumed.
Codex AI; attributed native Green/test graph,
Mathlib Lp/indicator and finite-support pairing calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

theorem halfspace_native_squared_test_first_row_ae {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i)
      (globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => 2*η.toFun x*PDE.partialDeriv i η.toFun x := by
  filter_upwards [halfspace_native_test_first_row_ae (squaredCutoff η) i] with x hx
  rw [hx]
  change PDE.partialDeriv i (fun y => η.toFun y*η.toFun y) x=_
  have heta : ContDiff ℝ ∞ η.toFun := η.contDiff
  rw [PDE.partialDeriv_mul (heta.differentiable (by simp) x)
    (heta.differentiable (by simp) x)]
  ring

theorem native_halfspace_lower_tail_trace_moments_finite_measure {m : ℕ}
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ (⊤ : ENNReal))
    (H K : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hη : ∀ x,|η.toFun x| ≤ 1) (hχ : ∀ x,|χ.toFun x| ≤ 1)
    (hχ1 : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1)
    (hDη : ∀ x,|PDE.partialDeriv (Fin.last m) η.toFun x| ≤ K)
    (hTcap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → |wkpBaseCoordinateCLM T x| ≤ H)
    (hTzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ tsupport η.toFun → x ∉ E → wkpBaseCoordinateCLM T x=0)
    (hDTzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      η.toFun x ≠ 0 → x ∉ E →
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T x=0) :
    let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let DT := wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩;
    |⟪trace m T,trace m V⟫_ℝ| ≤ Real.sqrt (μ0.real E)*‖q • DT‖+H*K*μ0.real E ∧
    |⟪trace m T,trace m V2⟫_ℝ| ≤ Real.sqrt (μ0.real E)*‖q • DT‖+2*H*K*μ0.real E := by
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
  let DT := wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T
  let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
  let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
  let W := globalTestFunctionToUpperH1Linear m ⟨χ,subset_univ _⟩
  have hWeightedSupport : ∀ᵐ x ∂μ0,x ∉ E → (q • DT : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) x=0 := by
    filter_upwards [hDTzero,testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η,
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) q DT] with x hd hqx hm
    intro hx
    change (q • DT : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) x=q x*DT x at hm
    have hq : q x=η.toFun x := hqx
    rw [hm,hq]
    by_cases hz : η.toFun x=0
    · rw [hz,zero_mul]
    · rw [show DT x=0 from hd hz hx,mul_zero]
  have hFirst (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
      (hψ : ∀ x,|ψ.toFun x| ≤ 1) :
      |⟪wkpBaseCoordinateCLM (globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩),q • DT⟫_ℝ| ≤
        Real.sqrt (μ0.real E)*‖q • DT‖ := by
    have hh := real_L2_abs_inner_le_finite_support μ0
      (wkpBaseCoordinateCLM (globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩))
      (q • DT) E hE hμE 1 zero_le_one
      (by
        filter_upwards [halfspace_native_test_base_ae ψ] with x hx
        intro _h
        rw [hx,Real.norm_eq_abs]
        exact hψ x) hWeightedSupport
    simpa only [one_mul] using hh
  have hDtV : |⟪DT,wkpBaseCoordinateCLM V⟫_ℝ| ≤ Real.sqrt (μ0.real E)*‖q • DT‖ := by
    rw [halfspace_native_test_plateau_pairing DT η χ hχ1]
    exact hFirst χ hχ
  have hDtV2 : |⟪DT,wkpBaseCoordinateCLM V2⟫_ℝ| ≤ Real.sqrt (μ0.real E)*‖q • DT‖ := by
    have heq := halfspace_native_test_product_pairing DT η η
    change ⟪ DT,wkpBaseCoordinateCLM V2⟫_ℝ=
      ⟪ wkpBaseCoordinateCLM V,q • DT⟫_ℝ at heq
    rw [heq]
    exact hFirst η hη
  have hD1 := halfspace_native_test_first_row_ae η (Fin.last m)
  have hD2 := halfspace_native_squared_test_first_row_ae η (Fin.last m)
  have hSecond1 : |⟪wkpBaseCoordinateCLM T,
      wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V⟫_ℝ| ≤ H*K*μ0.real E := by
    apply real_L2_abs_inner_le_finite_product_support μ0 _ _ E hE hμE H K hH hK
    · exact hTcap.mono (fun x hx h => by rw [Real.norm_eq_abs];exact hx h)
    · filter_upwards [hD1] with x hx
      intro _h
      rw [hx,Real.norm_eq_abs]
      exact hDη x
    · filter_upwards [hD1,hTzero] with x hd hz
      intro hx
      rw [hd]
      by_cases hs : x ∈ tsupport η.toFun
      · rw [hz hs hx,zero_mul]
      · rw [PDE.partialDeriv_eq_zero_of_notMem_tsupport (Fin.last m) hs,mul_zero]
  have hSecond2 : |⟪wkpBaseCoordinateCLM T,
      wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V2⟫_ℝ| ≤ H*(2*K)*μ0.real E := by
    apply real_L2_abs_inner_le_finite_product_support μ0 _ _ E hE hμE H (2*K) hH (by positivity)
    · exact hTcap.mono (fun x hx h => by rw [Real.norm_eq_abs];exact hx h)
    · filter_upwards [hD2] with x hx
      intro _h
      rw [hx,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
      have hh := mul_le_mul (hη x) (hDη x) (abs_nonneg _) zero_le_one
      nlinarith only [hh]
    · filter_upwards [hD2,hTzero] with x hd hz
      intro hx
      rw [hd]
      by_cases hs : x ∈ tsupport η.toFun
      · rw [hz hs hx,zero_mul]
      · have hηx : η.toFun x=0 := by
          by_contra hh
          exact hs (subset_tsupport η.toFun hh)
        rw [hηx,mul_zero,zero_mul,mul_zero]
  have hg1 := native_halfspace_H1_normal_green T V
  have hg2 := native_halfspace_H1_normal_green T V2
  have hM1 : |⟪trace m T,trace m V⟫_ℝ| ≤
      |⟪DT,wkpBaseCoordinateCLM V⟫_ℝ|+
        |⟪wkpBaseCoordinateCLM T,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V⟫_ℝ| := by
    have he : ⟪trace m T,trace m V⟫_ℝ= -(⟪DT,wkpBaseCoordinateCLM V⟫_ℝ+
      ⟪wkpBaseCoordinateCLM T,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V⟫_ℝ) := by
      linarith only [hg1]
    rw [he,abs_neg]
    exact abs_add_le _ _
  have hM2 : |⟪trace m T,trace m V2⟫_ℝ| ≤
      |⟪DT,wkpBaseCoordinateCLM V2⟫_ℝ|+
        |⟪wkpBaseCoordinateCLM T,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V2⟫_ℝ| := by
    have he : ⟪trace m T,trace m V2⟫_ℝ= -(⟪DT,wkpBaseCoordinateCLM V2⟫_ℝ+
      ⟪wkpBaseCoordinateCLM T,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V2⟫_ℝ) := by
      linarith only [hg2]
    rw [he,abs_neg]
    exact abs_add_le _ _
  dsimp only
  constructor <;> linarith only [hM1,hM2,hDtV,hDtV2,hSecond1,hSecond2]

end WeightedCalderon.CriticalRegularity
