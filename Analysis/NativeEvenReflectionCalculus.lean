module

public import HalfspaceSupportedH1Sobolev
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual function/measure reflection calculus before a boundary strip alternative.
The genuine native H1 even extension has the exact even/odd first weak rows;
the true reflection preserves every boundary-centered ball. Actual measurable
reflection change of variables gives the factor TWO integral identity.
These are function and measure statements, with NO reflected PDE assertion.
Reuse PDEAtlas Team Apache-2.0 first-order extension and halfspace geometry at
pinned 5667695a5658fd715b2b0066e961f33fe056b258; Mathlib measure-preserving
Bochner calculus. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem nativeEvenH1_coordinate {n : ℕ} [Fact (0 < n)]
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) (i : Fin n) :
    wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U)=
      if i=PDE.Common.lastIndex (n := n) then
        HalfSpace.oddExtendLp (n := n) (p := 2)
          (wkpCoordinateCLM (singleDerivIndex n i) U)
      else HalfSpace.evenExtendLp (n := n) (p := 2)
        (wkpCoordinateCLM (singleDerivIndex n i) U) := by
  change SobolevSpace.Extension.GraphSpace.HalfSpace.extendAmbient
    (n := n) (p := 2) U.val (singleDerivIndex n i)=_
  by_cases hi : i=PDE.Common.lastIndex (n := n) <;>
    simp only [SobolevSpace.Extension.GraphSpace.HalfSpace.extendAmbient_apply,
      SobolevSpace.Extension.GraphSpace.HalfSpace.extendLpAt,firstOrderRows_singleDerivIndex,
      wkpCoordinateCLM_apply,hi,ite_true,ite_false]

theorem native_halfspace_piecewise_swap_ae {n : ℕ} [Fact (0 < n)]
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun x => if x (PDE.Common.lastIndex (n := n))<0 then f x else g x)
      =ᵐ[volume] fun x => if x ∈ HalfSpace.upper n then g x else f x := by
  filter_upwards [compl_mem_ae_iff.mpr (HalfSpace.volume_boundary (n := n))] with x hx
  change x (PDE.Common.lastIndex (n := n))≠0 at hx
  change (if x (PDE.Common.lastIndex (n := n))<0 then f x else g x)=
    (if 0<x (PDE.Common.lastIndex (n := n)) then g x else f x)
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos h,if_neg (not_lt_of_ge h.le)]
  · rw [if_neg (not_lt_of_ge h.le),if_pos h]

theorem nativeEvenH1_base_piecewise_ae {n : ℕ} [Fact (0 < n)]
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) :
    (wkpBaseCoordinateCLM (nativeEvenH1 U) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] fun x => if x ∈ HalfSpace.upper n then wkpBaseCoordinateCLM U x
        else wkpBaseCoordinateCLM U (HalfSpace.reflect n x) := by
  rw [nativeEvenH1_base]
  have h := HalfSpace.evenExtendLp_apply_ae_piecewise_of_ae_eq (n := n) (p := 2)
    (wkpBaseCoordinateCLM U) _ Filter.EventuallyEq.rfl
  exact h.trans (native_halfspace_piecewise_swap_ae _ _)

theorem nativeEvenH1_coordinate_piecewise_ae {n : ℕ} [Fact (0 < n)]
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) (i : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n i) (nativeEvenH1 U) :
      EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] fun x => if x ∈ HalfSpace.upper n then
        wkpCoordinateCLM (singleDerivIndex n i) U x
      else if i=PDE.Common.lastIndex (n := n) then
        -wkpCoordinateCLM (singleDerivIndex n i) U (HalfSpace.reflect n x)
      else wkpCoordinateCLM (singleDerivIndex n i) U (HalfSpace.reflect n x) := by
  rw [nativeEvenH1_coordinate]
  by_cases hi : i=PDE.Common.lastIndex (n := n)
  · rw [if_pos hi]
    have h := HalfSpace.oddExtendLp_apply_ae_piecewise_of_ae_eq (n := n) (p := 2)
      (wkpCoordinateCLM (singleDerivIndex n i) U) _ Filter.EventuallyEq.rfl
    simpa only [hi,ite_true] using h.trans (native_halfspace_piecewise_swap_ae _ _)
  · rw [if_neg hi]
    have h := HalfSpace.evenExtendLp_apply_ae_piecewise_of_ae_eq (n := n) (p := 2)
      (wkpCoordinateCLM (singleDerivIndex n i) U) _ Filter.EventuallyEq.rfl
    simpa only [hi,ite_false] using h.trans (native_halfspace_piecewise_swap_ae _ _)

theorem native_reflect_mem_boundary_ball_iff {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HalfSpace.reflect n x ∈ ball P R ↔ x ∈ ball P R := by
  have he : dist (HalfSpace.reflect n x) P=dist x P := by
    rw [dist_comm,dist_eq_norm,HalfSpace.norm_sub_reflect_eq_of_mem_boundary n x hP,
      ← dist_eq_norm,dist_comm]
  simp only [mem_ball,he]

theorem native_halfspace_integral_reflection_twice {n : ℕ} [Fact (0 < n)]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Integrable f (domainMeasure n (HalfSpace.upper n))) :
    Integrable (fun x => (HalfSpace.upper n).indicator f x+
      (HalfSpace.lower n).indicator (fun y => f (HalfSpace.reflect n y)) x) volume ∧
    (∫ x,(HalfSpace.upper n).indicator f x+
      (HalfSpace.lower n).indicator (fun y => f (HalfSpace.reflect n y)) x)=
        2*(∫ x,f x ∂domainMeasure n (HalfSpace.upper n)) := by
  have hu : IntegrableOn f (HalfSpace.upper n) volume := hf
  have hl : IntegrableOn (fun x => f (HalfSpace.reflect n x)) (HalfSpace.lower n) volume :=
    (HalfSpace.measurePreserving_reflect_restrict_lower (n := n)).integrable_comp_of_integrable hf
  have hui := hu.integrable_indicator (HalfSpace.measurableSet_upper (n := n))
  have hli := hl.integrable_indicator (HalfSpace.measurableSet_lower (n := n))
  refine ⟨hui.add hli,?_⟩
  rw [integral_add hui hli,integral_indicator (HalfSpace.measurableSet_upper (n := n)),
    integral_indicator (HalfSpace.measurableSet_lower (n := n))]
  have hemb : MeasurableEmbedding (HalfSpace.reflect n) := by
    simpa using (HalfSpace.reflectLinearIsometryEquiv (n := n)).toHomeomorph.measurableEmbedding
  have hr := (HalfSpace.measurePreserving_reflect_restrict_lower (n := n)).integral_comp hemb f
  change (∫ x,f (HalfSpace.reflect n x) ∂domainMeasure n (HalfSpace.lower n))=
    (∫ x,f x ∂domainMeasure n (HalfSpace.upper n)) at hr
  change (∫ x,f x ∂domainMeasure n (HalfSpace.upper n))+
    (∫ x,f (HalfSpace.reflect n x) ∂domainMeasure n (HalfSpace.lower n))=_
  rw [hr]
  ring

end WeightedCalderon.CriticalRegularity
