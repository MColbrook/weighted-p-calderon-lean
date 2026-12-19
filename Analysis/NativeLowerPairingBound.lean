module

public import NativeNegativeMeasure

/-!
# Actual lower-set L2 restrictions and sharp measure-localized pairings

The restriction of a genuine L2 field to the true lower set is
constructed as an actual L2 class. Its uniform point bound gives the
true C*measure(E)^(1/2) norm estimate. A second L2 field vanishing outside
that set pairs identically with this restriction. Cauchy-Schwarz then
retains exactly that square-root measure factor. No lower-set norm or
pairing estimate is supplied as a premise.
Reuse: the previously proved native negative-load norm theorem,
Mathlib indicator/toLp, actual L2 integrals. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_native_lower_set_L2_restriction {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (f : DerivLp n 2 Ω)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤ C) :
    ∃ R : DerivLp n 2 Ω,
      (R : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (fun x => if wkpBaseCoordinateCLM u x < κ then f x else 0) ∧
      ‖R‖ ≤ C*(domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}^(1/2 : ℝ) := by
  let E := {x | wkpBaseCoordinateCLM u x < κ}
  have hE : MeasurableSet E := measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const
  have hMem := (Lp.memLp f).indicator hE.nullMeasurableSet
  let R : DerivLp n 2 Ω := hMem.toLp _
  have hR : (R : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      (fun x => if wkpBaseCoordinateCLM u x < κ then f x else 0) := hMem.coeFn_toLp
  have hfneg : ∀ᵐ x ∂domainMeasure n Ω,‖(-f : DerivLp n 2 Ω) x‖ ≤ C := by
    filter_upwards [Lp.coeFn_neg f,hf] with x hx hfx
    change (-f : DerivLp n 2 Ω) x= -f x at hx
    rw [hx,norm_neg]
    exact hfx
  have hRneg : (R : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      (fun x => if wkpBaseCoordinateCLM u x < κ then -(-f : DerivLp n 2 Ω) x else 0) := by
    filter_upwards [hR,Lp.coeFn_neg f] with x hx hneg
    change (-f : DerivLp n 2 Ω) x= -f x at hneg
    rw [hx,hneg,neg_neg]
  exact ⟨R,hR,native_negative_restricted_load_norm_le u (-f) R κ C hC hfneg hRneg⟩

theorem native_inner_eq_lower_restriction_of_support {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (f R g : DerivLp n 2 Ω)
    (hR : (R : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      (fun x => if wkpBaseCoordinateCLM u x < κ then f x else 0))
    (hg : ∀ᵐ x ∂domainMeasure n Ω,¬wkpBaseCoordinateCLM u x < κ → g x=0) :
    ⟪f,g⟫_ℝ=⟪R,g⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hR,hg] with x hx hgx
  by_cases h : wkpBaseCoordinateCLM u x < κ
  · rw [hx,if_pos h]
  · rw [hx,if_neg h,hgx h]
    simp

theorem native_abs_inner_lower_measure_bound {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (u : WkpSpaceOn n 1 2 Ω) (κ : ℝ) (f g : DerivLp n 2 Ω)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᵐ x ∂domainMeasure n Ω,‖f x‖ ≤ C)
    (hg : ∀ᵐ x ∂domainMeasure n Ω,¬wkpBaseCoordinateCLM u x < κ → g x=0) :
    |⟪f,g⟫_ℝ| ≤ C*(domainMeasure n Ω).real {x | wkpBaseCoordinateCLM u x < κ}^(1/2 : ℝ)*‖g‖ := by
  obtain ⟨R,hR,hRnorm⟩ := exists_native_lower_set_L2_restriction u κ f C hC hf
  rw [native_inner_eq_lower_restriction_of_support u κ f R g hR hg]
  exact (abs_real_inner_le_norm R g).trans (mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _))


end WeightedCalderon.CriticalRegularity
