module

public import NativeFullNormalReference
public import ChartClassicalDatum

/-! True range of the SAME full-normal reference field.
The reference norm is controlled by the actual FULL native gradient and
the constructed smooth datum gradient. The datum cap is constructed from
real compactly supported smooth Frechet derivatives, before any cap or
unknown state. No reference range, gradient continuity, boundary value
or numerical derivative certificate is supplied. This is native range
control only, not a boundary oscillation result. Reuse attributed actual
weak coordinate reconstruction and Mathlib compact-support calculus.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem euclidean_full_normal_reference_norm_le {n : ℕ}
    (v h : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ‖EuclideanSpace.single k (v k)+(h-EuclideanSpace.single k (h k))‖≤‖v‖+2*‖h‖ := by
  have hv : ‖EuclideanSpace.single k (v k)‖≤‖v‖ := by
    simpa only [PiLp.norm_single] using PiLp.norm_apply_le v k
  have hh : ‖EuclideanSpace.single k (h k)‖≤‖h‖ := by
    simpa only [PiLp.norm_single] using PiLp.norm_apply_le h k
  calc
    _ ≤ ‖EuclideanSpace.single k (v k)‖+‖h-EuclideanSpace.single k (h k)‖ := norm_add_le _ _
    _ ≤ ‖v‖+(‖h‖+‖EuclideanSpace.single k (h k)‖) := add_le_add hv (norm_sub_le _ _)
    _ ≤ ‖v‖+2*‖h‖ := by linarith

theorem native_full_normal_reference_range_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (W H : WkpSpaceOn n 2 2 D) (k : Fin n) :
    ∀ᵐ x ∂domainMeasure n D,
      ‖(nativeH1NormalReferenceField D W H k).val (baseIndex n 1) x‖≤
        ‖(nativeH1GradientField D (W+H)).val (baseIndex n 1) x‖+
          2*‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) x‖ := by
  have hN := native_H2_partial_base_eq_lower_derivative (W+H) k
  have hH (i : Fin n) := native_H2_partial_base_eq_lower_derivative H i
  filter_upwards [nativeH1NormalReferenceField_fullNormal_coordinate_ae D W H k (baseIndex n 1),
    nativeH1GradientField_base_ae D (W+H),
    wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) (W+H)),
    wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) H)] with x hr hp hvg hhg
  have hn : wkpBaseCoordinateCLM (partialDerivCLM k (W+H)) x=
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W+H)) x k := by
    exact (congrArg (fun q : DerivLp n 2 D => q x) hN).trans (hvg k).symm
  have ht : WithLp.toLp 2 (fun i : Fin n =>
      if i=k then 0 else wkpBaseCoordinateCLM (partialDerivCLM i H) x)=
        wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) x-
          EuclideanSpace.single k (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) x k) := by
    apply PiLp.ext
    intro i
    have hi := (congrArg (fun q : DerivLp n 2 D => q x) (hH i)).trans (hhg i).symm
    by_cases hik : i=k
    · subst i
      simp only [ite_true,PiLp.sub_apply,PiLp.single_apply,sub_self,PiLp.toLp_apply]
    · simp only [hik,ite_false,PiLp.sub_apply,PiLp.single_apply,sub_zero,PiLp.toLp_apply]
      exact hi
  rw [hr,hp]
  change ‖EuclideanSpace.single k (wkpBaseCoordinateCLM (partialDerivCLM k (W+H)) x)+
    WithLp.toLp 2 (fun i : Fin n => if i=k then 0 else wkpBaseCoordinateCLM (partialDerivCLM i H) x)‖≤_
  rw [hn,ht]
  exact euclidean_full_normal_reference_norm_le _ _ k

theorem exists_actual_native_chart_datum_gradient_cap {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    ∃ B : ℝ,0 < B ∧ ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2)
        (nativeChartDatumH2 E hEi f0 hf0 η)) y‖≤B := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y => η y*f0 (E.symm y)
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hc : HasCompactSupport f := η.hasCompactSupport.mul_right
  obtain ⟨C,hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  refine ⟨max C 1,lt_max_of_lt_right one_pos,?_⟩
  filter_upwards [nativeChartDatumH2_gradient_ae E hEi f0 hf0 η] with y hy
  rw [hy]
  change ‖gradient f y‖ ≤ max C 1
  rw [gradient,LinearIsometryEquiv.norm_map]
  exact (hC y).trans (le_max_left C 1)

end WeightedCalderon.CriticalRegularity
