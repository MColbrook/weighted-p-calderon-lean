module

public import UniformLocalL2
public import L2ConjugationTransfer
public import FamilyTestAdjoint

/-!
# Uniform higher regularity for the literal conjugated tested L2 equation

The exponential multiplication acts on actual local graphs and L2 classes.
The original unknown is only L2. Its conjugated adjoint equation is turned
into the actual unconjugated equation, all regularity is proved there,
and the inverse weight recovers the same original state. Constants depend
on the fixed phase and cutoffs, and are chosen before h.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev ContDiff
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile WeightedCalderon.CompactTest WeightedCalderon.WeakProblem

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2500000 in
theorem uniformFamily_conjugated_local_cutoff_all_orders
    (W : UniformEllipticFamily n) (μ : Approximation.Mollifier n) (k : ℕ)
    (χ : NativeTest n) (hχ : tsupport χ.toFun ⊆ (Ω : Set (Space n)))
    (Psi : Space n → ℝ) (hPsi : ContDiff ℝ ∞ Psi)
    (ψminus ψplus : NativeTest n)
    (hminus : ∀ x ∈ Ω, ψminus.toFun x = Real.exp (-Psi x))
    (hplus : ∀ x ∈ Ω, ψplus.toFun x = Real.exp (Psi x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius)
      (F : WkpSpaceOn n k 2 (Ω : Set (Space n))) (u : LocalL2 Ω),
      (∀ φ : SmoothTest Ω,
        (∫ x, u x * exponentialConjugation Psi hPsi (familyTestAdjoint W s) φ x
          ∂volume.restrict (Ω : Set (Space n))) =
          ∫ x, wkpBaseCoordinateCLM F x * φ x ∂volume.restrict (Ω : Set (Space n))) →
      ∃ U : WkpSpaceOn n (k + 2) 2 univ,
        baseRepresentative U =ᵐ[domainMeasure n univ] (fun x ↦ χ.toFun x * u x) ∧
        scaledGraphSum (s : ℝ) U ≤ C * (scaledGraphSum (s : ℝ) F + ‖u‖) := by
  obtain ⟨CL, hCL, hreg⟩ := uniformFamily_L2_local_all_orders W Ω.isOpen μ k χ hχ
  let Cm := cutoffForcingScaledConstant n k ψminus
  let Cp := cutoffForcingScaledConstant n (k + 2) ψplus
  let M := ‖testJetTop (asGlobalTest ψminus) []‖
  have hCm : 0 ≤ Cm := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    (compactTopJetSum_nonneg _ _)
  have hCp : 0 ≤ Cp := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    (compactTopJetSum_nonneg _ _)
  have hM : 0 ≤ M := norm_nonneg _
  refine ⟨Cp * CL * (Cm + M), mul_nonneg (mul_nonneg hCp hCL) (add_nonneg hCm hM), ?_⟩
  intro s F u heq
  obtain ⟨G, hG, hGnorm⟩ := exists_local_cutoff_product_scaled Ω.isOpen (s : ℝ) s.property.1.le
    (s.property.2.trans W.radius_le_one) ψminus F
  let z := localTestMultiplier ψminus u
  have hGclass : wkpBaseCoordinateCLM G = localTestMultiplier ψminus (wkpBaseCoordinateCLM F) :=
    Lp.ext (hG.trans (localTestMultiplier_ae ψminus (wkpBaseCoordinateCLM F)).symm)
  have hOriginal := original_adjoint_equation_of_conjugated_L2 Psi hPsi ψminus hminus
    (familyTestAdjoint W s) u (wkpBaseCoordinateCLM F) heq
  have hz : FamilyAdjointEquation W s z (wkpBaseCoordinateCLM G) := by
    rw [hGclass]
    exact familyAdjointEquation_of_family_test_equation W s z _ hOriginal
  obtain ⟨Z, hZ, hZnorm⟩ := hreg s G z hz
  let U := nativeCompactMultiplier (k + 2) ψplus Z
  have hlocal : (fun x ↦ ψplus.toFun x * z x) =ᵐ[domainMeasure n (Ω : Set (Space n))]
      (u : Space n → ℝ) := by
    filter_upwards [localTestMultiplier_ae ψminus u, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    dsimp only [z]
    rw [hx, hplus x hxΩ, hminus x hxΩ, ← mul_assoc, ← Real.exp_add]
    simp
  have hU : baseRepresentative U =ᵐ[domainMeasure n univ] (fun x ↦ χ.toFun x * u x) := by
    have hcut := cutoff_mul_ae_of_local_ae Ω.isOpen.measurableSet χ hχ _ _ hlocal
    filter_upwards [nativeCompactMultiplier_base_ae ψplus Z, hZ, hcut] with x hx hy hz
    change baseRepresentative U x = _
    rw [hx, hy, ← hz]
    ring
  have hzNorm : ‖z‖ ≤ M * ‖u‖ := norm_localTestMultiplier_le ψminus u
  have hR : scaledGraphSum (s : ℝ) G + ‖z‖ ≤
      (Cm + M) * (scaledGraphSum (s : ℝ) F + ‖u‖) := by
    have hprod1 := mul_nonneg hCm (norm_nonneg u)
    have hprod2 := mul_nonneg hM (scaledGraphSum_nonneg s.property.1.le F)
    nlinarith only [hGnorm, hzNorm, hprod1, hprod2]
  refine ⟨U, hU, ?_⟩
  calc
    _ ≤ Cp * scaledGraphSum (s : ℝ) Z := nativeCompactMultiplier_scaled_norm μ (s : ℝ)
      s.property.1.le (s.property.2.trans W.radius_le_one) (k + 2) ψplus Z
    _ ≤ Cp * (CL * (scaledGraphSum (s : ℝ) G + ‖z‖)) := mul_le_mul_of_nonneg_left hZnorm hCp
    _ ≤ Cp * (CL * ((Cm + M) * (scaledGraphSum (s : ℝ) F + ‖u‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hCL) hCp
    _ = _ := by ring

end WeightedCalderon.Friedrichs
