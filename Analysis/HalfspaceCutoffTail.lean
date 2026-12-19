module
public import HalfspaceSuperlevelEnergy
public import AdmissibleCutoffSobolev

/-! True single-cutoff boundary tails and their localized L2 moment budget.
The positive part of the actual level cutoff and ker(trace)=H10 construct
the genuine cutoff-tail graph from the native trace bound. The cutoff-row
norm is controlled by the ACTUAL localized tail L2 moment, with no global
upper bound on the unknown and no finite ambient measure assumption.
Reuse: attributed actual PDEAtlas trace, positive-part, weak-derivative and
cutoff proofs through the checked imports; Mathlib real L2 integral norm.
New proof assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem halfspace_cutoff_upperTail_mem_H10 {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ x,0 ≤ η x) :
    cutoffCLM η (halfspaceUpperTailState k hk U) ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
  let S := halfspaceLevelCutoff η k U
  let v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
    ⟨halfspacePositivePart S,halfspace_positive_levelCutoff_mem_H10 η
      (fun y => hη (joinTangentialNormal (y,0))) k U htrace⟩
  have he : cutoffCLM η (halfspaceUpperTailState k hk U) = v.val := by
    apply WkpSpaceOn.ext_of_base_ae (HalfSpace.isOpen_upper (m+1))
    filter_upwards [cutoffCLM_base_apply_ae η (halfspaceUpperTailState k hk U),
      halfspaceUpperTailState_base_ae k hk U,
      halfspacePositivePart_base_ae S,halfspaceLevelCutoff_base_ae η k U] with x hc ht hp hs
    change wkpBaseCoordinateCLM (cutoffCLM η (halfspaceUpperTailState k hk U)) x =
      wkpBaseCoordinateCLM (halfspacePositivePart S) x
    change wkpBaseCoordinateCLM (cutoffCLM η (halfspaceUpperTailState k hk U)) x =
      η.toFun x*wkpBaseCoordinateCLM (halfspaceUpperTailState k hk U) x at hc
    change wkpBaseCoordinateCLM S x = η.toFun x*(wkpBaseCoordinateCLM U x-k) at hs
    rw [hc,ht,hp,hs]
    by_cases h : 0 ≤ wkpBaseCoordinateCLM U x-k
    · rw [max_eq_left h]
      symm
      apply max_eq_left
      exact mul_nonneg (hη x) h
    · rw [max_eq_right (le_of_not_ge h),mul_zero]
      symm
      apply max_eq_right
      exact mul_nonpos_of_nonneg_of_nonpos (hη x) (le_of_not_ge h)
  rw [he]
  exact v.property

 def halfspaceUpperCutoffState {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ x,0 ≤ η x) : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
  ⟨cutoffCLM η (halfspaceUpperTailState k hk U),
    halfspace_cutoff_upperTail_mem_H10 U k hk htrace η hη⟩

 theorem halfspace_cutoff_derivative_tail_moment_bound {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hηE : tsupport η.toFun ⊆ E) (B : ℝ) (hB : 0 ≤ B)
    (hD : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ B) (i : Fin (m+1)) :
    ‖(partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i •
      wkpBaseCoordinateCLM (halfspaceUpperTailState k hk U) :
        DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2 ≤
      B^2*∫ x in E,‖wkpBaseCoordinateCLM (halfspaceUpperTailState k hk U) x‖^2
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1)) := by
  let μ := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let T := halfspaceUpperTailState k hk U
  let Y : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
  have hy : (Y : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[μ]
      fun x => PDE.iteratedPartialDeriv [i] η.toFun x*wkpBaseCoordinateCLM T x := by
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i) (wkpBaseCoordinateCLM T),
      partialTestFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η i] with x hx hd
    exact hx.trans (congrArg (·*wkpBaseCoordinateCLM T x) hd)
  have hd (x : EuclideanSpace ℝ (Fin (m+1))) : ‖PDE.iteratedPartialDeriv [i] η.toFun x‖ ≤ B := by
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
  rw [CriticalRegularity.real_L2_norm_sq_integral μ Y]
  exact (integral_mono_ae hYi hci hle).trans_eq (by
    rw [integral_indicator hE,integral_const_mul])

end WeightedCalderon.Extension
