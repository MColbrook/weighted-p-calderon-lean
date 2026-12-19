module

public import AdjointRange
public import CompactTestL2
public import PDE.Analysis.MeasureTheory.Lp.IndicatorExtension
public import PDE.Analysis.MeasureTheory.Lp.Restriction

/-!
# Actual L2(U) dual solution operator on the genuine compact-test domain

The domain is the literal restricted-measure L2 space. The construction
uses the actual closed range and Hilbert adjoint from AdjointRange.
Zero extension and restriction are the proved PDEAtlas/Mathlib maps.
An operator-specific coercive estimate is an explicit input to the
general theorem and must be discharged for the actual PDE separately.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

abbrev LocalL2 (Ω : TopologicalSpace.Opens (Space n)) :=
  Lp ℝ 2 (volume.restrict (Ω : Set (Space n)))

def localTestL2 : SmoothTest Ω →ₗ[ℝ] LocalL2 Ω :=
  (Lp.restrictionCLMOfLE (E := ℝ) (p := 2)
    (μ := volume.restrict (Ω : Set (Space n))) (ν := volume)
    Measure.restrict_le_self).toLinearMap.comp toL2

def zeroExtendL2 (Ω : TopologicalSpace.Opens (Space n)) :
    LocalL2 Ω →ₗᵢ[ℝ] AmbientL2 n :=
  Lp.extendByZeroₗᵢ (𝕜 := ℝ) Ω.isOpen.measurableSet

theorem localTestL2_coe_ae (φ : SmoothTest Ω) :
    (localTestL2 φ : Space n → ℝ) =ᵐ[volume.restrict (Ω : Set (Space n))]
      (φ : Space n → ℝ) := by
  have hr := Lp.restrictionCLMOfLE_apply_ae (E := ℝ) (p := 2)
    (μ := volume.restrict (Ω : Set (Space n))) (ν := volume)
    Measure.restrict_le_self (toL2 φ)
  exact hr.trans (ae_restrict_of_ae (toL2_coe_ae φ))

theorem zeroExtend_localTestL2 (φ : SmoothTest Ω) :
    zeroExtendL2 Ω (localTestL2 φ) = toL2 φ := by
  apply Lp.ext
  have he := Lp.extendByZeroₗᵢ_apply_ae (𝕜 := ℝ) (p := 2)
    Ω.isOpen.measurableSet (localTestL2 φ)
  have hr := (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).mp
    (localTestL2_coe_ae φ)
  have hzero : (Ω : Set (Space n)).indicator (φ : Space n → ℝ) = (φ : Space n → ℝ) := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hφ : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
      simp [hx, hφ]
  exact he.trans (hr.trans (by simpa only [hzero] using (toL2_coe_ae φ).symm))

def ambientTestOperator (T : Module.End ℝ (SmoothTest Ω)) :
    testSubspace Ω →ₗ[ℝ] AmbientL2 n :=
  (testSubspace Ω).subtype.comp (domainOperator T)

theorem ambientTestOperator_apply (T : Module.End ℝ (SmoothTest Ω)) (φ : SmoothTest Ω) :
    ambientTestOperator T (testEquiv Ω φ) = toL2 (T φ) := by
  change (domainOperator T (testEquiv Ω φ) : AmbientL2 n) = _
  rw [domainOperator_apply, testEquiv_coe]

def localDualRightInverse (T : Module.End ℝ (SmoothTest Ω)) :
    LocalL2 Ω →L[ℝ] LocalL2 Ω :=
  (zeroExtendL2 Ω).toContinuousLinearMap.adjoint.comp
    ((AdjointRange.dualRightInverse (testSubspace Ω) (ambientTestOperator T)).comp
      (zeroExtendL2 Ω).toContinuousLinearMap)

theorem localDualRightInverse_pairing (T : Module.End ℝ (SmoothTest Ω)) (C : ℝ)
    (hbound : ∀ φ : SmoothTest Ω, ‖toL2 φ‖ ≤ C * ‖toL2 (T φ)‖)
    (f : LocalL2 Ω) (φ : SmoothTest Ω) :
    ⟪localDualRightInverse T f, localTestL2 (T φ)⟫_ℝ = ⟪f, localTestL2 φ⟫_ℝ := by
  have hb (v : testSubspace Ω) : ‖(v : AmbientL2 n)‖ ≤ C * ‖ambientTestOperator T v‖ := by
    obtain ⟨ψ, rfl⟩ := (testEquiv Ω).surjective v
    simpa only [testEquiv_coe, ambientTestOperator_apply] using hbound ψ
  have hd := AdjointRange.dualRightInverse_pairing (testSubspace Ω)
    (ambientTestOperator T) C hb (zeroExtendL2 Ω f) (testEquiv Ω φ)
  calc
    _ = ⟪AdjointRange.dualRightInverse (testSubspace Ω) (ambientTestOperator T)
        (zeroExtendL2 Ω f), toL2 (T φ)⟫_ℝ := by
      change ⟪(zeroExtendL2 Ω).toContinuousLinearMap.adjoint _,
        localTestL2 (T φ)⟫_ℝ = _
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪AdjointRange.dualRightInverse (testSubspace Ω) (ambientTestOperator T)
        (zeroExtendL2 Ω f), zeroExtendL2 Ω (localTestL2 (T φ))⟫_ℝ = _
      rw [zeroExtend_localTestL2]
    _ = ⟪zeroExtendL2 Ω f, toL2 φ⟫_ℝ := by
      simpa only [ambientTestOperator_apply, testEquiv_coe] using hd
    _ = ⟪zeroExtendL2 Ω f, zeroExtendL2 Ω (localTestL2 φ)⟫_ℝ := by
      rw [zeroExtend_localTestL2]
    _ = _ := (zeroExtendL2 Ω).inner_map_map f (localTestL2 φ)

theorem localDualRightInverse_bound (T : Module.End ℝ (SmoothTest Ω)) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ φ : SmoothTest Ω, ‖toL2 φ‖ ≤ C * ‖toL2 (T φ)‖)
    (f : LocalL2 Ω) : ‖localDualRightInverse T f‖ ≤ C * ‖f‖ := by
  have hb (v : testSubspace Ω) : ‖(v : AmbientL2 n)‖ ≤ C * ‖ambientTestOperator T v‖ := by
    obtain ⟨ψ, rfl⟩ := (testEquiv Ω).surjective v
    simpa only [testEquiv_coe, ambientTestOperator_apply] using hbound ψ
  have hE : ‖(zeroExtendL2 Ω).toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro g
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, one_mul, le_rfl]
  have hEa : ‖(zeroExtendL2 Ω).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hE
  change ‖(zeroExtendL2 Ω).toContinuousLinearMap.adjoint
    (AdjointRange.dualRightInverse (testSubspace Ω) (ambientTestOperator T)
      (zeroExtendL2 Ω f))‖ ≤ _
  calc
    _ ≤ ‖AdjointRange.dualRightInverse (testSubspace Ω) (ambientTestOperator T)
        (zeroExtendL2 Ω f)‖ := by
      exact ((zeroExtendL2 Ω).toContinuousLinearMap.adjoint.le_opNorm _).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hEa (norm_nonneg _))
    _ ≤ C * ‖zeroExtendL2 Ω f‖ :=
      AdjointRange.dualRightInverse_bound (testSubspace Ω) (ambientTestOperator T) C hC hb _
    _ = _ := by rw [LinearIsometry.norm_map]

theorem localDualRightInverse_opNorm_le (T : Module.End ℝ (SmoothTest Ω)) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ φ : SmoothTest Ω, ‖toL2 φ‖ ≤ C * ‖toL2 (T φ)‖) :
    ‖localDualRightInverse T‖ ≤ C :=
  (localDualRightInverse T).opNorm_le_bound hC (localDualRightInverse_bound T C hC hbound)

theorem localDualRightInverse_integral (T : Module.End ℝ (SmoothTest Ω)) (C : ℝ)
    (hbound : ∀ φ : SmoothTest Ω, ‖toL2 φ‖ ≤ C * ‖toL2 (T φ)‖)
    (f : LocalL2 Ω) (φ : SmoothTest Ω) :
    (∫ x, localDualRightInverse T f x * T φ x ∂volume.restrict (Ω : Set (Space n))) =
      ∫ x, f x * φ x ∂volume.restrict (Ω : Set (Space n)) := by
  calc
    _ = ⟪localDualRightInverse T f, localTestL2 (T φ)⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [localTestL2_coe_ae (T φ)] with x hx
      simp [hx, mul_comm]
    _ = ⟪f, localTestL2 φ⟫_ℝ := localDualRightInverse_pairing T C hbound f φ
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [localTestL2_coe_ae φ] with x hx
      simp [hx, mul_comm]


end

end WeightedCalderon.CompactTest
