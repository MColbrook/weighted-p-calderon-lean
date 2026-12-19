module
public import NonsymmetricH1CutoffEnergy
public import HalfspaceWindowCaccioppoli

/-! True H1 hard-tail localization for a nonsymmetric matrix on a chart
window. The actual squared-cutoff H1 test requires no trace order. Its
weak rows vanish off the attained upper window, so replacing the matrix
only there preserves the literal one-test identity. No full-halfspace
PDE, symmetric part certificate or normal-trace hypothesis is inserted.
Reuse: attributed native upper-tail, indicator and cutoff weak rows.
New proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev Distributions Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem native_H1_cutoff_gradient_sq_le {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (T : WkpSpaceOn n 1 2 Ω) :
    ‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      2*(∑ i : Fin n,‖(testFunctionLpTop (Ω := Ω) η •
        wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)‖^2)+
      2*(∑ i : Fin n,‖(partialTestFunctionLpTop (Ω := Ω) η i •
        wkpBaseCoordinateCLM T : DerivLp n 2 Ω)‖^2) := by
  rw [norm_wkpGradientCLM_sq_eq_sum_deriv_sq]
  change (∑ i : Fin n,‖wkpCoordinateCLM (singleDerivIndex n i) (cutoffCLM η T)‖^2) ≤ _
  have ht (i : Fin n) :
      ‖wkpCoordinateCLM (singleDerivIndex n i) (cutoffCLM η T)‖^2 ≤
      2*‖(testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)‖^2+
      2*‖(partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T : DerivLp n 2 Ω)‖^2 := by
    rw [native_H1_cutoff_derivative]
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)
        (partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T)) 2
    nlinarith only [h,sq_nonneg
      (‖(testFunctionLpTop (Ω := Ω) η • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 Ω)‖-
        ‖(partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T : DerivLp n 2 Ω)‖)]
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum] using Finset.sum_le_sum (fun i _ => ht i)

 theorem halfspace_H1_window_test_rows_zero_off {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1))))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hηE : tsupport η.toFun ⊆ E) (i : Fin (m+1)) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ E ∩ {x | k < wkpBaseCoordinateCLM U x} →
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U)) x = 0 := by
  let T := halfspaceUpperTailState k hk U
  let V := cutoffCLM (squaredCutoff η) T
  have hs := cutoffCLM_singleDeriv_tsupport_indicator_ae (squaredCutoff η) T i
  filter_upwards [hs,cutoffCLM_singleDeriv_apply_ae (squaredCutoff η) T i,
    halfspaceUpperTailState_derivative_ae k hk U i,
    halfspaceUpperTailState_base_ae k hk U] with x hsx hv hd hb hx
  by_cases he : x ∈ E
  · have hn : ¬k < wkpBaseCoordinateCLM U x := fun hc => hx ⟨he,hc⟩
    have hz : wkpCoordinateCLM (singleDerivIndex (m+1) i) T x = 0 := hd.trans (ite_eq_right hn)
    have hz0 : wkpBaseCoordinateCLM T x = 0 := hb.trans (max_eq_right (sub_nonpos.mpr (le_of_not_gt hn)))
    change wkpCoordinateCLM (singleDerivIndex (m+1) i) V x = _ at hv ⊢
    rw [hv]
    change (squaredCutoff η).toFun x * wkpCoordinateCLM (singleDerivIndex (m+1) i) T x +
      PDE.iteratedPartialDeriv [i] (squaredCutoff η).toFun x * wkpBaseCoordinateCLM T x = 0
    rw [hz,hz0,mul_zero,mul_zero,add_zero]
  · have ht : x ∉ tsupport (squaredCutoff η).toFun :=
      fun hy => he (hηE (tsupport_squaredCutoff_subset η hy))
    rw [indicator_of_notMem ht] at hsx
    exact hsx.symm

 theorem halfspace_window_nonsymmetric_H1_vector_energy_of_test {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) (hηE : tsupport η.toFun ⊆ E)
    (α : ℝ) (hα : 0 < α)
    (hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        α*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i)
    (hEq : nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))) =
      -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j)
        (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))⟫_ℝ)) :
    let T := halfspaceUpperTailState k hk U
    let B := halfspaceWindowMatrix E hE U k A α
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let X := fun i : Fin (m+1) => q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
    let Y := fun i : Fin (m+1) => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤
      (8*(∑ i : Fin (m+1),∑ j : Fin (m+1),‖B i j‖)^2+2*α^2)*(∑ i,‖Y i‖^2)+
        4*(∑ j,‖(q • halfspaceSuperlevelLoad k U (F j) :
          DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2) := by
  let S := E ∩ {x | k < wkpBaseCoordinateCLM U x}
  have hS : MeasurableSet S := hE.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  let B := indicatorMatrix S hS A α
  let T := halfspaceUpperTailState k hk U
  let V := cutoffCLM (squaredCutoff η) T
  have hB : AEUniformlyElliptic B α := by
    apply indicatorMatrix_elliptic S hS A α α hα le_rfl
    filter_upwards [hEll] with x hx hs
    exact hx hs.1 hs.2
  have hz (i : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ S → wkpCoordinateCLM (singleDerivIndex (m+1) i) V x = 0 :=
    halfspace_H1_window_test_rows_zero_off E U k hk η hηE i
  have hp : nativeMatrixBilinear B (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) T)
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V) =
      nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
        (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V) := by
    unfold nativeMatrixBilinear
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [multiplicationCoefficientOperator_apply_ae B i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) T),
      multiplicationCoefficientOperator_apply_ae A i j (wkpCoordinateCLM (singleDerivIndex (m+1) j) U),
      indicatorMatrix_ae S hS A α i j,halfspaceUpperTailState_derivative_ae k hk U j,hz i]
      with x hb ha hc hd hv
    by_cases hs : x ∈ S
    · have hlt : k < wkpBaseCoordinateCLM U x := hs.2
      rw [hb,ha,hc,ite_eq_left hs,hd,ite_eq_left hlt]
    · simp only [hv hs,inner_zero_right]
  have hl : (∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ) =
      ∑ j,⟪halfspaceSuperlevelLoad k U (F j),wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro j _
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [halfspaceSuperlevelLoad_ae k U (F j),hz j] with x hx hv
    by_cases he : k < wkpBaseCoordinateCLM U x
    · rw [hx,ite_eq_left he]
    · have hnot : x ∉ S := fun hs => he hs.2
      simp only [hv hnot,inner_zero_right]
  apply native_nonsymmetric_H1_cutoff_vector_energy B hB
    (fun j => halfspaceSuperlevelLoad k U (F j)) T η
  exact hp.trans (hEq.trans (congrArg (fun t : ℝ => -t) hl))

end WeightedCalderon.Extension
