module

public import UniformConjugatedRegularity
public import LocalSemiclassicalHilbert

/-!
# Literal local Hilbert semiclassical estimate for the actual conjugated equation

Arbitrary local Hk data are allowed. The smooth exponential weights are
constructed from one fixed compact cutoff equal to one on the domain.
The output is the actual original L2 state on a relatively compact inner
open set, measured in the manuscript square-sum Sobolev norm.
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

variable {n k : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {V : Set (Space n)}

set_option backward.isDefEq.respectTransparency false

def exponentialTestCutoff (Psi : Space n → ℝ) (hPsi : ContDiff ℝ ∞ Psi) (χ : NativeTest n) : NativeTest n :=
  { toFun := fun x ↦ Real.exp (Psi x) * χ.toFun x
    contDiff' := hPsi.exp.mul χ.contDiff
    hasCompactSupport' := χ.hasCompactSupport.mul_left
    tsupport_subset' := subset_univ _ }

theorem exponentialTestCutoff_eq_exp (Psi : Space n → ℝ) (hPsi : ContDiff ℝ ∞ Psi)
    (χ : NativeTest n) (hχone : ∀ x ∈ Ω, χ.toFun x = 1) (x : Space n) (hx : x ∈ Ω) :
    (exponentialTestCutoff Psi hPsi χ).toFun x = Real.exp (Psi x) := by
  change Real.exp (Psi x) * χ.toFun x = _
  rw [hχone x hx, mul_one]

theorem norm_base_le_localScaledHilbertNorm (h : ℝ) (F : WkpSpaceOn n k 2 (Ω : Set (Space n))) :
    ‖wkpBaseCoordinateCLM F‖ ≤ localScaledHilbertNorm h F := by
  apply Real.le_sqrt_of_sq_le
  have he := Finset.single_le_sum
    (s := (Finset.univ : Finset (DerivIndex n k)))
    (f := fun d ↦ (h ^ d.toList.length * ‖wkpCoordinateCLM d F‖) ^ 2)
    (fun d hd ↦ sq_nonneg _) (Finset.mem_univ (baseIndex n k))
  simpa only [baseIndex_toList, List.length_nil, pow_zero, one_mul,
    wkpBaseCoordinateCLM_apply, wkpCoordinateCLM_apply] using he

set_option maxHeartbeats 2000000 in
theorem uniformFamily_conjugated_local_estimate
    (W : UniformEllipticFamily n) (μ : Approximation.Mollifier n) (k : ℕ)
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ (Ω : Set (Space n)))
    (Psi : Space n → ℝ) (hPsi : ContDiff ℝ ∞ Psi)
    (χ : NativeTest n) (hχone : ∀ x ∈ Ω, χ.toFun x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius)
      (F : WkpSpaceOn n k 2 (Ω : Set (Space n))) (u : LocalL2 Ω),
      (∀ φ : SmoothTest Ω,
        (∫ x, u x * exponentialConjugation Psi hPsi (familyTestAdjoint W s) φ x
          ∂volume.restrict (Ω : Set (Space n))) =
          ∫ x, wkpBaseCoordinateCLM F x * φ x ∂volume.restrict (Ω : Set (Space n))) →
      ∃ U : WkpSpaceOn n (k + 2) 2 V,
        baseRepresentative U =ᵐ[domainMeasure n V] (u : Space n → ℝ) ∧
        localScaledHilbertNorm (s : ℝ) U ≤ C * (localScaledHilbertNorm (s : ℝ) F + ‖u‖) := by
  obtain ⟨ψ, hψ, hψone, -, -⟩ := TestFunction.exists_eq_one_on_compact Ω.isOpen hVc hVΩ
  let ψminus := exponentialTestCutoff (-Psi) hPsi.neg χ
  let ψplus := exponentialTestCutoff Psi hPsi χ
  obtain ⟨CL, hCL, hreg⟩ := uniformFamily_conjugated_local_cutoff_all_orders W μ k ψ hψ Psi hPsi
    ψminus ψplus (fun x hx ↦ exponentialTestCutoff_eq_exp (-Psi) hPsi.neg χ hχone x hx)
    (fun x hx ↦ exponentialTestCutoff_eq_exp Psi hPsi χ hχone x hx)
  let c : ℝ := (Fintype.card (DerivIndex n k) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨CL * (c + 1), mul_nonneg hCL (by linarith), ?_⟩
  intro s F u heq
  obtain ⟨U, hU, hUnorm⟩ := hreg s F u heq
  let Z := restrictCLM hV.measurableSet (subset_univ V) U
  have hbase : baseRepresentative Z =ᵐ[domainMeasure n V] (u : Space n → ℝ) := by
    have hb := ae_mono (domainMeasure_le (subset_univ V)) hU
    filter_upwards [hb, ae_restrict_mem hV.measurableSet,
      restrictCLM_apply_ae hV.measurableSet (subset_univ V) U (baseIndex n (k + 2))] with x hx hxV hr
    change baseRepresentative Z x = baseRepresentative U x at hr
    rw [hr, hx, hψone x (subset_closure hxV), one_mul]
  have hF := (localScaledHilbertNorm_compare_sum s.property.1.le F).2
  have hHF : 0 ≤ localScaledHilbertNorm (s : ℝ) F := Real.sqrt_nonneg _
  have hprod := mul_nonneg hc (norm_nonneg u)
  have hR : scaledGraphSum (s : ℝ) F + ‖u‖ ≤
      (c + 1) * (localScaledHilbertNorm (s : ℝ) F + ‖u‖) := by
    nlinarith only [hF, hHF, hprod]
  refine ⟨Z, hbase, ?_⟩
  calc
    _ ≤ scaledGraphSum (s : ℝ) Z := (localScaledHilbertNorm_compare_sum s.property.1.le Z).1
    _ ≤ scaledGraphSum (s : ℝ) U := scaledGraphSum_restrict_le hV.measurableSet (subset_univ V) s.property.1.le U
    _ ≤ CL * (scaledGraphSum (s : ℝ) F + ‖u‖) := hUnorm
    _ ≤ CL * ((c + 1) * (localScaledHilbertNorm (s : ℝ) F + ‖u‖)) := mul_le_mul_of_nonneg_left hR hCL
    _ = _ := by ring

end WeightedCalderon.Friedrichs
