module

public import NativeProductDilation
public import OffDiagonalNativeTensor
public import Proof.CalderonN.DilationHarmonic
public import Proof.CalderonN.MetricVolumeDifferential
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact genuine Lebesgue Jacobians for the diagonal and full off-diagonal product under a positive dilation. They are respectively lambda^(-n) and lambda^(-2n). Actual metric-volume density is evaluated at lambda*x; no density or change-of-variables premise is supplied. Codex AI; Mathlib Apache-2.0 actual finite-dimensional Haar transport reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeDilatedDomain_smul_image (S : Opens E) (lam : ℝ) (hlam : lam ≠ 0) :
    lam • (nativeDilatedDomain S lam : Set E) = (S : Set E) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hlam]
  change lam • (lam⁻¹ • x) ∈ (S : Set E) ↔ x ∈ (S : Set E)
  simp only [smul_smul,mul_inv_cancel₀ hlam,one_smul]

theorem native_dilated_domain_integral (S : Opens E) (lam : ℝ) (hlam : 0 < lam) (F : E → ℝ) :
    (∫ x in (nativeDilatedDomain S lam : Set E),F (lam • x)) =
      (lam^n)⁻¹ * ∫ y in (S : Set E),F y := by
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  simpa only [hdim,nativeDilatedDomain_smul_image S lam hlam.ne',smul_eq_mul] using
    Measure.setIntegral_comp_smul_of_pos (volume : Measure E) F
      (nativeDilatedDomain S lam : Set E) hlam

theorem native_metric_diagonal_dilation_integral (S : Opens E) (lam : ℝ) (hlam : 0 < lam)
    (g : MetricField n) (Ψ : E × E → ℝ) :
    (∫ x in (nativeDilatedDomain S lam : Set E),Ψ (x,x)*chartVolume (dilatedMetric g lam) x) =
      (lam^n)⁻¹ * ∫ y in (S : Set E),Ψ (lam⁻¹ • y,lam⁻¹ • y)*chartVolume g y := by
  have h := native_dilated_domain_integral S lam hlam
    (fun y => Ψ (lam⁻¹ • y,lam⁻¹ • y)*chartVolume g y)
  simpa only [smul_smul,inv_mul_cancel₀ hlam.ne',one_smul,chartVolume,dilatedMetric] using h

theorem nativeOffDiagonalDilatedDomain_smul_image (S : Opens E) (lam : ℝ) (hlam : lam ≠ 0) :
    lam • (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E)) =
      (nativeOffDiagonalDomain S : Set (E × E)) := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hlam]
  change (lam • (lam⁻¹ • z.1) ∈ (S : Set E) ∧
      lam • (lam⁻¹ • z.2) ∈ (S : Set E) ∧ lam⁻¹ • z.1 ≠ lam⁻¹ • z.2) ↔
    (z.1 ∈ (S : Set E) ∧ z.2 ∈ (S : Set E) ∧ z.1 ≠ z.2)
  simp only [smul_smul,mul_inv_cancel₀ hlam,one_smul]
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun he => h.2.2 (congrArg (fun x : E => lam⁻¹ • x) he)⟩
  · intro h
    refine ⟨h.1,h.2.1,fun he => h.2.2 ?_⟩
    have hh := congrArg (fun x : E => lam • x) he
    simpa only [smul_smul,mul_inv_cancel₀ hlam,one_smul] using hh

theorem native_offDiagonal_dilation_integral (S : Opens E) (lam : ℝ) (hlam : 0 < lam)
    (F : E × E → ℝ) :
    (∫ z in (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E)),F (lam • z)) =
      (lam^(n+n))⁻¹ * ∫ z in (nativeOffDiagonalDomain S : Set (E × E)),F z := by
  letI : (volume : Measure (E × E)).IsAddHaarMeasure := by
    change ((volume : Measure E).prod (volume : Measure E)).IsAddHaarMeasure
    infer_instance
  have hdim : Module.finrank ℝ (E × E) = n+n := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin]
  simpa only [hdim,nativeOffDiagonalDilatedDomain_smul_image S lam hlam.ne',smul_eq_mul] using
    Measure.setIntegral_comp_smul_of_pos (volume : Measure (E × E)) F
      (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E)) hlam

end WeightedCalderon.DistributionRegularity
end
