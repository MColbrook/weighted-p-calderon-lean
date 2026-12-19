module

public import NativeNormalReferenceFields
public import CompactChartGeometry
public import NativeMaximumComponentAmplitude

/-! Actual pointwise/component-to-physical gradient conversion on compact charts.
The genuine native vector reconstruction supplies every component identity.
The exact sqrt(n) Euclidean loss and the actual compact derivative bound
construct ONE geometric multiplier before every domain/state/amplitude.
No numerical chart norm, gradient representation or cap certificate is supplied.
Reuse attributed PDEAtlas native component CLM and Mathlib Euclidean norm
identities, including the argument of NativeMaximumComponentAmplitude by
Codex AI. New assembly Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem euclidean_norm_le_sqrt_card_of_component_bound {n : ℕ}
    (q : EuclideanSpace ℝ (Fin n)) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i,|q i| ≤ M) :
    ‖q‖ ≤ Real.sqrt (n : ℝ)*M := by
  have hs : ‖q‖^2 ≤ (n : ℝ)*M^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin n,M^2 := Finset.sum_le_sum (fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) hM).2 (by simpa only [Real.norm_eq_abs] using h i))
      _ = _ := by simp
  have hr : (Real.sqrt (n : ℝ)*M)^2=(n : ℝ)*M^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).1
    (hs.trans_eq hr.symm)

theorem nativeH1GradientField_component_ae {n : ℕ}
    (Dom : Opens (EuclideanSpace ℝ (Fin n))) (Z : WkpSpaceOn n 2 2 Dom)
    (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Dom,
      ((nativeH1GradientField Dom Z).val (baseIndex n 1) x) i=
        wkpBaseCoordinateCLM (partialDerivCLM i Z) x := by
  filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae
    (fun j : Fin n => partialDerivCLM j Z) (baseIndex n 1)] with x hx
  change ((VectorValued.ofComponentsCLM (fun j : Fin n => partialDerivCLM j Z)).val
    (baseIndex n 1) x) i=_
  rw [hx]
  rfl

theorem exists_actual_chart_physical_cap_of_component_caps {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target) :
    ∃ C : ℝ,0 < C ∧ 1 ≤ C ∧
      ∀ (Dom : Opens (EuclideanSpace ℝ (Fin n))) (Z : WkpSpaceOn n 2 2 Dom)
        (O : Set (EuclideanSpace ℝ (Fin n))),O ⊆ K →
      ∀ M : ℝ,0 ≤ M →
      (∀ i,∀ᵐ x ∂domainMeasure n Dom,x ∈ O →
        |wkpBaseCoordinateCLM (partialDerivCLM i Z) x| ≤ M) →
      ∀ᵐ x ∂domainMeasure n Dom,x ∈ O →
        ‖chartGradientMap E x ((nativeH1GradientField Dom Z).val (baseIndex n 1) x)‖ ≤ C*M := by
  obtain ⟨J0,J1,D0,κ,hJ0,hJ1,hD0,hκ,hGeom⟩ :=
    exists_actual_compact_chart_geometry E hE hEi K hK hKt
  let C : ℝ := D0*Real.sqrt (n : ℝ)+1
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg hD0.le (Real.sqrt_nonneg (n : ℝ))]
  refine ⟨C,zero_lt_one.trans_le hC1,hC1,?_⟩
  intro Dom Z O hOK M hM hcap
  filter_upwards [ae_all_iff.mpr hcap,
    ae_all_iff.mpr (nativeH1GradientField_component_ae Dom Z)] with x hc hp hx
  let q : EuclideanSpace ℝ (Fin n) := (nativeH1GradientField Dom Z).val (baseIndex n 1) x
  have hq : ‖q‖ ≤ Real.sqrt (n : ℝ)*M :=
    euclidean_norm_le_sqrt_card_of_component_bound q M hM
      (fun i => by dsimp only [q];rw [hp i];exact hc i hx)
  have hD : ‖chartGradientMap E x q‖ ≤ D0*‖q‖ := by
    change ‖(fderiv ℝ (fun y => E y) (E.symm x)).adjoint q‖ ≤ _
    calc
      _ ≤ ‖(fderiv ℝ (fun y => E y) (E.symm x)).adjoint‖*‖q‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun y => E y) (E.symm x)‖*‖q‖ := by
        rw [LinearIsometryEquiv.norm_map]
      _ ≤ D0*‖q‖ := mul_le_mul_of_nonneg_right (hGeom x (hOK hx)).2.2.1 (norm_nonneg _)
  exact hD.trans (by
    have hh := mul_le_mul_of_nonneg_left hq hD0.le
    dsimp only [C]
    nlinarith only [hh,hM])

end WeightedCalderon.CriticalRegularity
