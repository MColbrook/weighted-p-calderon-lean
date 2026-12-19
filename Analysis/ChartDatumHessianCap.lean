module

public import NativeSmoothDatumShift
public import ChartClassicalDatum
public import NativeFullNormalMatrix

/-! Actual uniform weak-Hessian cap of the genuine smooth chart datum.
Real native weak uniqueness identifies every Hessian row with the
classical ordered derivative. Compact support and continuity construct
one finite jet bound before all unknowns/caps; no datum-Hessian budget
is supplied. The actual compact chart datum then supplies every
transverse row in the full-normal load.
Reuse attributed PDEAtlas smooth-to-weak and compact partial derivative
calculus, Mathlib finite range bounds, and the actual datum graph.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_smooth_H2_datum_hessian_cap {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∃ B : ℝ,0 < B ∧ ∀ H : WkpSpaceOn n 2 2 Ω,
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] F) →
      ∀ i j : Fin n,∀ᵐ x ∂domainMeasure n Ω,
        |wkpCoordinateCLM (singleDerivIndex n i) (partialDerivCLM j H) x|≤B := by
  classical
  have hb (i j : Fin n) : ∃ B : ℝ,∀ x,‖PDE.iteratedPartialDeriv [i,j] F x‖≤B :=
    (PDE.contDiff_top_iteratedPartialDeriv hF [i,j]).continuous.bounded_above_of_compact_support
      (SobolevSpace.hasCompactSupport_iteratedPartialDeriv hFc [i,j])
  choose C hC using hb
  obtain ⟨B,hB⟩ := (Set.finite_range (fun ij : Fin n×Fin n => C ij.1 ij.2)).bddAbove
  refine ⟨max B 1,lt_max_of_lt_right one_pos,?_⟩
  intro H hH i j
  have hbase : (wkpBaseCoordinateCLM (partialDerivCLM j H) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] PDE.partialDeriv j F := by
    rw [native_first_field_base_eq_lower_coordinate]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn hΩ
      (lowerOrderCLM (by omega : 1≤2) H) ((hF.of_le (by simp)).contDiffOn) hH j
  have hFj : ContDiff ℝ ∞ (PDE.partialDeriv j F) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hF [j]
  have hrow := wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn hΩ (partialDerivCLM j H)
    ((hFj.of_le (by simp)).contDiffOn) hbase i
  filter_upwards [hrow] with x hx
  rw [hx]
  have hc : C i j≤ max B 1 := (hB ⟨(i,j),rfl⟩).trans (le_max_left _ _)
  simpa only [Real.norm_eq_abs,PDE.iteratedPartialDeriv] using (hC i j x).trans hc

theorem exists_actual_chart_tangent_datum_cap {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (η : _root_.TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    ∃ B : ℝ,0 < B ∧ ∀ k l j : Fin n,∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      |nativeTangentDatumRow (nativeChartDatumH2 E hEi f0 hf0 η) k l j x|≤B := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y => η y*f0 (E.symm y)
  have hF : ContDiff ℝ ∞ F := η.contDiff.mul (hf0.comp hEi)
  have hFc : HasCompactSupport F := η.hasCompactSupport.mul_right
  obtain ⟨B,hB,hcap⟩ := exists_actual_smooth_H2_datum_hessian_cap (HalfSpace.isOpen_upper n) F hF hFc
  have hh := hcap (nativeChartDatumH2 E hEi f0 hf0 η)
    (nativeChartDatumH2_base_ae E hEi f0 hf0 η)
  refine ⟨B,hB,?_⟩
  intro k l j
  by_cases hj : j=k
  · filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure n (HalfSpace.upper n))] with x hx
    simpa only [nativeTangentDatumRow,hj,ite_true,hx,Pi.zero_apply,abs_zero] using hB.le
  · simpa only [nativeTangentDatumRow,hj,ite_false] using hh l j

end WeightedCalderon.CriticalRegularity
