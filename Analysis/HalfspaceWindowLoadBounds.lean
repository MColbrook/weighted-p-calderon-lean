module
public import HalfspaceActiveLoadBounds

/-! True cutoff-load measure estimate from bounds only in its chart window.
The original L2 load may be unbounded both off the superlevel and outside
E. The actual compact cutoff is zero outside E, so its genuine product
with the true superlevel restriction is globally bounded by M and has
actual support in E intersect {base(U)>k}. Only E has finite measure.
No global load cap, derivative infinity bound or finite-halfspace instance.
Reuse: author's checked finite-set L2 norm/indicator argument, adapted from
the attributed BoundaryDivergenceTest proof and analytic real norm identity.
New proof assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem halfspace_cutoff_window_load_norm_sq_le {m : ℕ}
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k M : ℝ) (hM : 0 ≤ M)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1)
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞)
    (hηE : tsupport η.toFun ⊆ E)
    (hF : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ‖F x‖ ≤ M) :
    ‖(testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η • halfspaceSuperlevelLoad k U F :
      DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2 ≤
      M^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x}) := by
  let μ := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let S := E ∩ {x | k < wkpBaseCoordinateCLM U x}
  let G := halfspaceSuperlevelLoad k U F
  let Y : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η • G
  have hS : MeasurableSet S := hE.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hμS : μ S ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (show S ⊆ E from inter_subset_left))
      (lt_top_iff_ne_top.mpr hμE)).ne
  have hy : (Y : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[μ] fun x => η x*G x := by
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η) G,
      testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η] with x hx hq
    exact hx.trans (congrArg (·*G x) hq)
  have hb : ∀ᵐ x ∂μ,‖Y x‖ ≤ M := by
    filter_upwards [hy,halfspaceSuperlevelLoad_ae k U F,hF] with x hx hg hf
    by_cases he : x ∈ E
    · rw [hx,hg,norm_mul]
      have hηnorm : ‖η x‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_of_nonneg (hη x).1]
        exact (hη x).2
      by_cases h : k < wkpBaseCoordinateCLM U x
      · rw [ite_eq_left h]
        exact (mul_le_mul hηnorm (hf he h) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
      · simpa only [ite_eq_right h,norm_zero,mul_zero] using hM
    · have hq : η x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => he (hηE ht))
      simpa only [hx,hq,zero_mul,norm_zero] using hM
  have hs : (Y : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[μ] S.indicator Y := by
    filter_upwards [hy,halfspaceSuperlevelLoad_ae k U F] with x hx hg
    change G x = (if k < wkpBaseCoordinateCLM U x then F x else 0) at hg
    by_cases h : x ∈ S
    · exact (indicator_of_mem h Y).symm
    · have hz : Y x = 0 := by
        by_cases he : x ∈ E
        · have hn : ¬k < wkpBaseCoordinateCLM U x := fun ht => h ⟨he,ht⟩
          simp only [hx,hg,ite_eq_right hn,mul_zero]
        · have hq : η x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => he (hηE ht))
          simp only [hx,hq,zero_mul]
      rw [indicator_of_notMem h,hz]
  exact L2_supported_norm_sq_le_of_finite μ Y S hS hμS M hM hb hs

end WeightedCalderon.Extension
