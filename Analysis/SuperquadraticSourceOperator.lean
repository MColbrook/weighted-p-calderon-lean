module

public import SuperquadraticGradientRepresentation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A genuine bounded source operator in the actual superquadratic
weighted completion is constructed from a proved local H1 restriction.
Its variational equation is the actual L2 integral. For sources supported
in the observation window, it agrees on every genuine compact smooth
test with the full-domain source functional. Source uniqueness follows
from actual weighted-test density. Reuse: Mathlib's Hilbert adjoint/Riesz
representation and actual restriction maps, Apache-2.0.
New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : SmoothBoundedDomain (m + 1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)

variable (V : Set (Space (m + 1))) (hV : IsOpen V)

local notation "ν" => volume.restrict ((D.carrier : Set (Space (m + 1))) ∩ V)

 def windowValueMap (I : (M).toSubmodule →L[ℝ] H¹(V)) : (M).toSubmodule →L[ℝ] Lp ℝ 2 ν :=
  (Lp.restrictionCLMOfLE (show ν ≤ SobolevSpace.domainMeasure (m + 1) V from
    Measure.restrict_mono inter_subset_right le_rfl)).comp (wkpBaseCoordinateCLM.comp I)

 def windowSourceOperator (I : (M).toSubmodule →L[ℝ] H¹(V)) : Source →L[ℝ] (M).toSubmodule := by
  letI : CompleteSpace (M).toSubmodule := (M).isClosed.completeSpace_coe
  exact (windowValueMap D C hp hC γ a hγm hγnonneg hγC ha V I).adjoint.comp
    (Lp.restrictionCLMOfLE (show ν ≤ domainMeasure D.carrier from
      Measure.restrict_mono inter_subset_left le_rfl))


 theorem window_source_equation (I : (M).toSubmodule →L[ℝ] H¹(V)) (F : Source) (z : (M).toSubmodule) :
    ⟪windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I F,z⟫_ℝ = ∫ x, F x * wkpBaseCoordinateCLM (I z) x ∂ν := by
  letI : CompleteSpace (M).toSubmodule := (M).isClosed.completeSpace_coe
  let ρ : Source →L[ℝ] Lp ℝ 2 ν := Lp.restrictionCLMOfLE (show ν ≤ domainMeasure D.carrier from
    Measure.restrict_mono inter_subset_left le_rfl)
  let W := windowValueMap D C hp hC γ a hγm hγnonneg hγC ha V I
  change ⟪W.adjoint (ρ F),z⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  have hf := Lp.restrictionCLMOfLE_apply_ae
    (show ν ≤ domainMeasure D.carrier from Measure.restrict_mono inter_subset_left le_rfl) F
  have hz := Lp.restrictionCLMOfLE_apply_ae
    (show ν ≤ SobolevSpace.domainMeasure (m + 1) V from
      Measure.restrict_mono inter_subset_right le_rfl) (wkpBaseCoordinateCLM (I z))
  apply integral_congr_ae
  filter_upwards [hf,hz] with x hfx hzx
  change ⟪(ρ F) x,(W z) x⟫_ℝ = _
  change ⟪(ρ F) x, (Lp.restrictionCLMOfLE _ (wkpBaseCoordinateCLM (I z))) x⟫_ℝ = _
  rw [hfx,hzx]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

 theorem window_source_product_integrable (I : (M).toSubmodule →L[ℝ] H¹(V)) (F : Source) (z : (M).toSubmodule) :
    Integrable (fun x => F x * wkpBaseCoordinateCLM (I z) x) ν := by
  let ρ : Source →L[ℝ] Lp ℝ 2 ν := Lp.restrictionCLMOfLE (show ν ≤ domainMeasure D.carrier from
    Measure.restrict_mono inter_subset_left le_rfl)
  let W := windowValueMap D C hp hC γ a hγm hγnonneg hγC ha V I
  apply (L2.integrable_inner (𝕜 := ℝ) (ρ F) (W z)).congr
  have hf := Lp.restrictionCLMOfLE_apply_ae
    (show ν ≤ domainMeasure D.carrier from Measure.restrict_mono inter_subset_left le_rfl) F
  have hz := Lp.restrictionCLMOfLE_apply_ae
    (show ν ≤ SobolevSpace.domainMeasure (m + 1) V from
      Measure.restrict_mono inter_subset_right le_rfl) (wkpBaseCoordinateCLM (I z))
  filter_upwards [hf,hz] with x hfx hzx
  change ⟪(ρ F) x,(W z) x⟫_ℝ = _
  change ⟪(ρ F) x,(Lp.restrictionCLMOfLE _ (wkpBaseCoordinateCLM (I z))) x⟫_ℝ = _
  rw [hfx,hzx]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

include hV in
 theorem window_integral_eq_global (f : Space (m + 1) → ℝ)
    (hz : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ V → f x = 0) :
    (∫ x, f x ∂ν) = ∫ x, f x ∂domainMeasure D.carrier := by
  have hμ : ν = (domainMeasure D.carrier).restrict V := by
    simp only [domainMeasure, Measure.restrict_restrict hV.measurableSet]
    rw [inter_comm]
  rw [hμ, ← integral_indicator hV.measurableSet]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases hxV : x ∈ V
  · exact indicator_of_mem hxV f
  · rw [indicator_of_notMem hxV, hx hxV]

 theorem window_source_equation_on_test
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ V → F x = 0)
    (φ : SmoothTest D.carrier) :
    ⟪windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I F,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier := by
  rw [window_source_equation]
  have hb : (wkpBaseCoordinateCLM (I (e φ)) : Space (m + 1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m + 1) V] (φ : Space (m + 1) → ℝ) := by
    rw [hi]
    exact testRestrictionFun_base D V φ
  have hνV : ν ≤ SobolevSpace.domainMeasure (m + 1) V :=
    Measure.restrict_mono inter_subset_right le_rfl
  calc
    _ = ∫ x, F x * φ x ∂ν := integral_congr_ae ((hb.filter_mono (ae_mono hνV)).mono (fun x hx => congrArg (fun y => F x * y) hx))
    _ = _ := window_integral_eq_global D V hV _ (by
      filter_upwards [hF] with x hx hxV
      rw [hx hxV, zero_mul])

 theorem form_element_unique_of_test_pairings
    (r s : (M).toSubmodule)
    (h : ∀ φ : SmoothTest D.carrier, ⟪r,e φ⟫_ℝ = ⟪s,e φ⟫_ℝ) : r = s := by
  have heq : (fun z : (M).toSubmodule => ⟪r,z⟫_ℝ) = fun z => ⟪s,z⟫_ℝ := by
    apply (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha).equalizer
      (by fun_prop) (by fun_prop)
    funext φ
    exact h φ
  have hh : ⟪r-s,r-s⟫_ℝ = 0 := by
    rw [inner_sub_left, congrFun heq (r-s), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

end WeightedCalderon.SuperquadraticSource

end
