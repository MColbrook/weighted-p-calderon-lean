module

public import NativeSuperlevelCoefficient
public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivatives
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Normalization

/-!
# Actual constant rescaling of native bounded-load weak equations

Both the coefficient matrix and the actual H1 state may be multiplied by
constants. The scalar L2 load acquires their product. Actual affine
normalization, ellipticity, coefficient norms and AE base/gradient
representatives are proved; no normalized equation or desired bound is
supplied as a replacement for the input PDE.

The affine derivative argument is adapted from PDEAtlas Team,
Apache-2.0, immutable commit 5667695a5658fd715b2b0066e961f33fe056b258,
DeGiorgi/Normalization.lean (homogeneous normalization). The actual
inhomogeneous rescaling and signed-coordinate assembly are new:
Codex AI. Mathlib Lp scalar actions and native continuous linear
forms are reused. These generic helpers do not establish original
critical-gradient continuity or a zero-level oscillation alternative.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem native_scaled_coefficient_action
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (s : ℝ) (i j : Fin n)
    (v : DerivLp n 2 Ω) :
    multiplicationCoefficientOperator (fun i j => s • A i j) i j v =
      s • multiplicationCoefficientOperator A i j v := by
  apply Lp.ext
  filter_upwards [
    multiplicationCoefficientOperator_apply_ae (fun i j => s • A i j) i j v,
    multiplicationCoefficientOperator_apply_ae A i j v,
    Lp.coeFn_smul s (A i j),
    Lp.coeFn_smul s (multiplicationCoefficientOperator A i j v)]
    with x hleft hright hA hscaled
  simp only [Pi.smul_apply,smul_eq_mul] at hA hscaled
  rw [hleft,hscaled,hA,hright]
  ring

theorem native_scaled_coefficient_form
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (s : ℝ)
    (u : WkpSpaceOn n 1 2 Ω) (v : Wkp0SpaceOn n 1 2 Ω) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator (fun i j => s • A i j)) u v =
      s * interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v := by
  simp_rw [interiorVariableCoeffForm_apply,native_scaled_coefficient_action,
    real_inner_smul_left,Finset.mul_sum]

theorem native_weak_equation_state_smul
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (u : WkpSpaceOn n 1 2 Ω) (hu : IsInteriorWeakDivergenceSolution A f u)
    (t : ℝ) :
    IsInteriorWeakDivergenceSolution A (t • f) (t • u) := by
  refine ⟨hu.1,fun v => ?_⟩
  rw [map_smul,smul_apply,hu.2 v]
  simp only [loadFunctional_apply,real_inner_smul_left,smul_eq_mul]

theorem native_weak_equation_coefficient_smul
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (u : WkpSpaceOn n 1 2 Ω) (hu : IsInteriorWeakDivergenceSolution A f u)
    (s : ℝ) :
    IsInteriorWeakDivergenceSolution (fun i j => s • A i j) (s • f) u := by
  refine ⟨hu.1,fun v => ?_⟩
  rw [native_scaled_coefficient_form,hu.2 v]
  simp only [loadFunctional_apply,real_inner_smul_left,smul_eq_mul]

theorem native_weak_equation_coefficient_state_smul
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (u : WkpSpaceOn n 1 2 Ω) (hu : IsInteriorWeakDivergenceSolution A f u)
    (s t : ℝ) :
    IsInteriorWeakDivergenceSolution (fun i j => s • A i j) ((s*t) • f) (t • u) := by
  have h := native_weak_equation_coefficient_smul A (t • f) (t • u)
    (native_weak_equation_state_smul A f u hu t) s
  simpa only [smul_smul] using h

theorem native_weak_equation_affine_normalization
    [IsFiniteMeasure (domainMeasure n Ω)]
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (u : WkpSpaceOn n 1 2 Ω) (hu : IsInteriorWeakDivergenceSolution A f u)
    (s t k : ℝ) :
    IsInteriorWeakDivergenceSolution (fun i j => s • A i j) ((s*t) • f)
      (t • (u-wkpConstant k)) := by
  have hD (j : Fin n) :
      wkpCoordinateCLM (singleDerivIndex n j) (u-wkpConstant k) =
        wkpCoordinateCLM (singleDerivIndex n j) u := by
    have hc : wkpCoordinateCLM (singleDerivIndex n j)
        (wkpConstant (n := n) (p := 2) (Ω := Ω) k) = 0 :=
      Lp.ext ((wkpConstant_deriv_ae k j).trans
        (Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)).symm)
    simp only [map_sub,hc,sub_zero]
  have hsub : IsInteriorWeakDivergenceSolution A f (u-wkpConstant k) := by
    refine ⟨hu.1,fun v => ?_⟩
    calc
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (u-wkpConstant k) v =
          interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v := by
        simp only [interiorVariableCoeffForm_apply,hD]
      _ = loadFunctional f v := hu.2 v
  exact native_weak_equation_coefficient_state_smul A f (u-wkpConstant k) hsub s t

theorem native_scaled_coefficient_norm_bound
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (s Λ : ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ Λ) :
    ∀ i j, ‖s • A i j‖ ≤ |s| * Λ := by
  intro i j
  simpa only [norm_smul,Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg s)

theorem native_scaled_coefficients_elliptic
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (α s : ℝ)
    (hA : AEUniformlyElliptic A α) (hs : 0 < s) :
    AEUniformlyElliptic (fun i j => s • A i j) (s*α) := by
  refine ⟨mul_pos hs hA.1,?_⟩
  filter_upwards [hA.2,ae_all_iff.mpr (fun i : Fin n =>
    ae_all_iff.mpr (fun j : Fin n => Lp.coeFn_smul s (A i j)))] with x hx hrep
  intro ξ
  calc
    (s*α)*(∑ i : Fin n,ξ i*ξ i) = s*(α*(∑ i : Fin n,ξ i*ξ i)) := by ring
    _ ≤ s*(∑ i : Fin n,∑ j : Fin n,A i j x*ξ j*ξ i) :=
      mul_le_mul_of_nonneg_left (hx ξ) hs.le
    _ = ∑ i : Fin n,∑ j : Fin n,(s • A i j) x*ξ j*ξ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hrep i j]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring

theorem native_state_smul_base_ae
    (u : WkpSpaceOn n 1 2 Ω) (t : ℝ) :
    (wkpBaseCoordinateCLM (t • u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => t * wkpBaseCoordinateCLM u x := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul t (wkpBaseCoordinateCLM u)] with x hx
  simpa only [Pi.smul_apply,smul_eq_mul] using hx

theorem native_state_smul_gradient_ae
    (u : WkpSpaceOn n 1 2 Ω) (t : ℝ) :
    (wkpGradientCLM (t • u) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] fun x => t • wkpGradientCLM u x := by
  rw [map_smul]
  exact Lp.coeFn_smul t (wkpGradientCLM u)

theorem native_signed_scalar_normalized_bound
    (u : WkpSpaceOn n 1 2 Ω) (μ s : ℝ) (hμ : 0 < μ) (hs : |s| ≤ 1)
    (hcap : ∀ᵐ x ∂domainMeasure n Ω, |wkpBaseCoordinateCLM u x| ≤ μ) :
    ∀ᵐ x ∂domainMeasure n Ω, |wkpBaseCoordinateCLM ((s/μ) • u) x| ≤ 1 := by
  filter_upwards [native_state_smul_base_ae u (s/μ),hcap] with x hx hbound
  rw [hx,abs_mul,abs_div,abs_of_pos hμ]
  calc
    (|s|/μ)*|wkpBaseCoordinateCLM u x| ≤
        (1/μ)*|wkpBaseCoordinateCLM u x| :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hs hμ.le) (abs_nonneg _)
    _ = |wkpBaseCoordinateCLM u x|/μ := by ring
    _ ≤ 1 := (div_le_iff₀ hμ).mpr (by simpa only [one_mul] using hbound)

theorem native_partial_base_bound_of_gradient_cap
    (W : WkpSpaceOn n 2 2 Ω) (N : ℝ)
    (hcap : ∀ᵐ x ∂domainMeasure n Ω,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ N)
    (k : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω, |wkpBaseCoordinateCLM (partialDerivCLM k W) x| ≤ N := by
  have hbase : wkpBaseCoordinateCLM (partialDerivCLM k W) =
      wkpCoordinateCLM (singleDerivIndex n k) (lowerOrderCLM (by omega : 1 ≤ 2) W) := by
    simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
      derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_singleDerivIndex]
    rfl
  rw [hbase]
  filter_upwards [hcap,wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)]
    with x hx hrow
  have hi := PiLp.norm_apply_le
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k
  rw [hrow k,Real.norm_eq_abs] at hi
  exact hi.trans hx

theorem native_signed_partial_normalized_bound
    (W : WkpSpaceOn n 2 2 Ω) (μ s : ℝ) (hμ : 0 < μ) (hs : |s| ≤ 1)
    (hcap : ∀ᵐ x ∂domainMeasure n Ω,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ μ)
    (k : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,
      |wkpBaseCoordinateCLM ((s/μ) • partialDerivCLM k W) x| ≤ 1 :=
  native_signed_scalar_normalized_bound (partialDerivCLM k W) μ s hμ hs
    (native_partial_base_bound_of_gradient_cap W μ hcap k)


theorem native_signed_load_normalized_bound
    (f : DerivLp n 2 Ω) (μ s M : ℝ) (hμ : 0 < μ) (hs : |s| ≤ 1)
    (hcap : ∀ᵐ x ∂domainMeasure n Ω, ‖f x‖ ≤ M*μ) :
    ∀ᵐ x ∂domainMeasure n Ω, ‖((s/μ) • f) x‖ ≤ M := by
  filter_upwards [Lp.coeFn_smul (s/μ) f,hcap] with x hx hbound
  have he : ‖((s/μ) • f) x‖ = (|s|/μ)*‖f x‖ := by
    simpa only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hμ]
      using congrArg norm hx
  rw [he]
  calc
    (|s|/μ)*‖f x‖ ≤ (1/μ)*‖f x‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hs hμ.le) (norm_nonneg _)
    _ = ‖f x‖/μ := by ring
    _ ≤ M := (div_le_iff₀ hμ).mpr hbound

end WeightedCalderon.CriticalRegularity
