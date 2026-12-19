module
public import InteriorPositiveVectorEnergy
public import HalfspaceCutoffTail
public import FiniteSetL2Load

/-! Genuine local L2 budgets for actual interior cutoff rows and positive-set
vector loads. No ambient finite-measure, trace or load-derivative premise.
Codex AI; direct attributed generalization of HalfspaceCutoffTail/
HalfspaceSuperlevelEnergy and Mathlib L2/integral/finite-support proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
 theorem actual_cutoff_derivative_local_L2_moment_bound {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (T : WkpSpaceOn n 1 2 Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (hηE : tsupport η.toFun ⊆ E) (B : ℝ) (hB : 0 ≤ B)
    (hD : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ B) (i : Fin n) :
    ‖(partialTestFunctionLpTop (Ω := Ω) η i •
      wkpBaseCoordinateCLM T :
        DerivLp n 2 (Ω))‖^2 ≤
      B^2*∫ x in E,‖wkpBaseCoordinateCLM T x‖^2
        ∂domainMeasure n (Ω) := by
  let μ := domainMeasure n (Ω)
  let Y : DerivLp n 2 (Ω) :=
    partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
  have hy : (Y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
      fun x => PDE.iteratedPartialDeriv [i] η.toFun x*wkpBaseCoordinateCLM T x := by
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (partialTestFunctionLpTop (Ω := Ω) η i) (wkpBaseCoordinateCLM T),
      partialTestFunctionLpTop_apply_ae (Ω := Ω) η i] with x hx hd
    exact hx.trans (congrArg (·*wkpBaseCoordinateCLM T x) hd)
  have hd (x : EuclideanSpace ℝ (Fin n)) : ‖PDE.iteratedPartialDeriv [i] η.toFun x‖ ≤ B := by
    change ‖fderiv ℝ η.toFun x (EuclideanSpace.single i 1)‖ ≤ B
    exact ((fderiv ℝ η.toFun x).le_opNorm _).trans
      (by simpa only [PiLp.norm_single,norm_one,mul_one] using hD x)
  have hYi : Integrable (fun x => ‖Y x‖^2) μ := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (Lp.memLp Y).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hTi : Integrable (fun x => ‖wkpBaseCoordinateCLM T x‖^2) μ := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (Lp.memLp (wkpBaseCoordinateCLM T)).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hci : Integrable (E.indicator (fun x => B^2*‖wkpBaseCoordinateCLM T x‖^2)) μ :=
    (hTi.const_mul _).indicator hE
  have hle : (fun x => ‖Y x‖^2) ≤ᵐ[μ]
      E.indicator (fun x => B^2*‖wkpBaseCoordinateCLM T x‖^2) := by
    filter_upwards [hy] with x hx
    by_cases he : x ∈ E
    · rw [indicator_of_mem he,hx,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hd x) 2) (sq_nonneg _)
    · have hd0 : PDE.iteratedPartialDeriv [i] η.toFun x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => he
          (hηE (PDE.tsupport_iteratedPartialDeriv_subset [i] η.toFun h)))
      simp only [hx,hd0,zero_mul,norm_zero,zero_pow (by norm_num : 2 ≠ 0),indicator_of_notMem he,le_refl]
  rw [real_L2_norm_sq_integral μ Y]
  exact (integral_mono_ae hYi hci hle).trans_eq (by
    rw [integral_indicator hE,integral_const_mul])

 theorem actual_interior_cutoff_positive_load_norm_sq_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (F : DerivLp n 2 (Ω))
    (U : WkpSpaceOn n 1 2 (Ω)) (M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ᵐ x ∂domainMeasure n (Ω),‖F x‖ ≤ M)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (hμE : domainMeasure n (Ω) E ≠ ∞)
    (hηE : tsupport η.toFun ⊆ E) :
    ‖(testFunctionLpTop (Ω := Ω) η • interiorPositiveLoad U F :
      DerivLp n 2 (Ω))‖^2 ≤
      M^2*(domainMeasure n (Ω)).real
        (E ∩ {x | 0 < wkpBaseCoordinateCLM U x}) := by
  let μ := domainMeasure n (Ω)
  let S := E ∩ {x | 0 < wkpBaseCoordinateCLM U x}
  let G := interiorPositiveLoad U F
  let Y : DerivLp n 2 (Ω) :=
    testFunctionLpTop (Ω := Ω) η • G
  have hS : MeasurableSet S := hE.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hμS : μ S ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (show S ⊆ E from inter_subset_left))
      (lt_top_iff_ne_top.mpr hμE)).ne
  have hy : (Y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] fun x => η x*G x := by
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (testFunctionLpTop (Ω := Ω) η) G,
      testFunctionLpTop_apply_ae (Ω := Ω) η] with x hx hq
    exact hx.trans (congrArg (·*G x) hq)
  have hb : ∀ᵐ x ∂μ,‖Y x‖ ≤ M := by
    filter_upwards [hy,interiorPositiveLoad_ae U F,hF] with x hx hg hf
    rw [hx,hg,norm_mul]
    have hηnorm : ‖η x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (hη x).1]
      exact (hη x).2
    by_cases h : 0 < wkpBaseCoordinateCLM U x
    · rw [ite_eq_left h]
      exact (mul_le_mul hηnorm hf (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    · simp only [ite_eq_right h,norm_zero,mul_zero]
      exact hM
  have hs : (Y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] S.indicator Y := by
    filter_upwards [hy,interiorPositiveLoad_ae U F] with x hx hg
    change G x = (if 0 < wkpBaseCoordinateCLM U x then F x else 0) at hg
    by_cases h : x ∈ S
    · exact (indicator_of_mem h Y).symm
    · have hz : Y x = 0 := by
        by_cases he : x ∈ E
        · have hn : ¬0 < wkpBaseCoordinateCLM U x := fun ht => h ⟨he,ht⟩
          simp only [hx,hg,ite_eq_right hn,mul_zero]
        · have hq : η x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => he (hηE ht))
          simp only [hx,hq,zero_mul]
      rw [indicator_of_notMem h,hz]
  exact WeightedCalderon.Extension.L2_supported_norm_sq_le_of_finite μ Y S hS hμS M hM hb hs

end WeightedCalderon.CriticalRegularity
