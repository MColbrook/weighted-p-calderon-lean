module
public import ActualUniformScaledCutoffMultipliers
public import CompactTestPairing
/-! Actual e^Psi and e^(-Psi) on a bounded physical room: ONE pair of full H^m
operators, literal AE readings, inverse identities on EVERY rough
state, and ONE h-independent bound in the exact Hh norm.
Compact multipliers are constructed from Psi and the true closure;
no coefficient-jet, multiplier bound or extension certificate.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_uniform_scaled_exponential_conjugation
    {n m : ℕ} (Ω : Set (ℝ^n)) (hΩ : IsOpen Ω)
    (hCompact : IsCompact (closure Ω)) (Psi : ℝ^n→ℝ)
    (hPsi : ContDiff ℝ ∞ Psi) :
    ∃ (P M : WkpSpaceOn n m 2 Ω →L[ℝ] WkpSpaceOn n m 2 Ω) (C : ℝ),
      0<C ∧
      (∀ U : WkpSpaceOn n m 2 Ω,
        baseRepresentative (P U)=ᵐ[domainMeasure n Ω]
          (fun x => Real.exp (Psi x)*baseRepresentative U x) ∧
        baseRepresentative (M U)=ᵐ[domainMeasure n Ω]
          (fun x => Real.exp (-Psi x)*baseRepresentative U x)) ∧
      (∀ U : WkpSpaceOn n m 2 Ω,P (M U)=U ∧ M (P U)=U) ∧
      ∀ h : ℝ,0 ≤ h → h ≤ 1 → ∀ U : WkpSpaceOn n m 2 Ω,
        localScaledHilbertNorm h (P U) ≤ C*localScaledHilbertNorm h U ∧
        localScaledHilbertNorm h (M U) ≤ C*localScaledHilbertNorm h U := by
  obtain ⟨xi,hXi,hOne,_,_⟩ :=
    TestFunction.exists_eq_one_on_compact isOpen_univ hCompact (subset_univ _)
  let pp : NativeTest n :=
    WeightedCalderon.CompactTest.multiplier (fun x => Real.exp (Psi x)) hPsi.exp xi
  let pm : NativeTest n :=
    WeightedCalderon.CompactTest.multiplier (fun x => Real.exp (-Psi x)) hPsi.neg.exp xi
  let P := actual_order_cutoffCLM Ω hΩ pp m
  let M := actual_order_cutoffCLM Ω hΩ pm m
  obtain ⟨Cp,hCp,hPBound⟩ := exists_actual_uniform_scaled_cutoff_multiplier_bound (m:=m) Ω hΩ pp
  obtain ⟨Cm,hCm,hMBound⟩ := exists_actual_uniform_scaled_cutoff_multiplier_bound (m:=m) Ω hΩ pm
  have hReading (U : WkpSpaceOn n m 2 Ω) :
      baseRepresentative (P U)=ᵐ[domainMeasure n Ω]
        (fun x => Real.exp (Psi x)*baseRepresentative U x) ∧
      baseRepresentative (M U)=ᵐ[domainMeasure n Ω]
        (fun x => Real.exp (-Psi x)*baseRepresentative U x) := by
    constructor
    · filter_upwards [actual_order_cutoffCLM_base_ae Ω hΩ pp U,
        ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
      change baseRepresentative (P U) x=_ at hx ⊢
      rw [hx]
      change (Real.exp (Psi x)*xi.toFun x)*baseRepresentative U x=_
      rw [hOne x (subset_closure hxΩ),mul_one]
    · filter_upwards [actual_order_cutoffCLM_base_ae Ω hΩ pm U,
        ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
      change baseRepresentative (M U) x=_ at hx ⊢
      rw [hx]
      change (Real.exp (-Psi x)*xi.toFun x)*baseRepresentative U x=_
      rw [hOne x (subset_closure hxΩ),mul_one]
  refine ⟨P,M,max Cp Cm,lt_of_lt_of_le hCp (le_max_left _ _),hReading,?_,?_⟩
  · intro U
    constructor
    · apply WkpSpaceOn.ext_of_base_ae hΩ
      filter_upwards [(hReading (M U)).1,(hReading U).2] with x hx hy
      change baseRepresentative (P (M U)) x=baseRepresentative U x
      rw [hx,hy,←mul_assoc,←Real.exp_add]
      simp
    · apply WkpSpaceOn.ext_of_base_ae hΩ
      filter_upwards [(hReading (P U)).2,(hReading U).1] with x hx hy
      change baseRepresentative (M (P U)) x=baseRepresentative U x
      rw [hx,hy,←mul_assoc,←Real.exp_add]
      simp
  · intro h hh hh1 U
    have hNorm : 0 ≤ localScaledHilbertNorm h U := Real.sqrt_nonneg _
    exact ⟨(hPBound h hh hh1 U).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hNorm),
      (hMBound h hh hh1 U).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hNorm)⟩

end WeightedCalderon.Friedrichs
end
