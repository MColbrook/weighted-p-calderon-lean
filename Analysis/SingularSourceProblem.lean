module

public import SingularCompletionRepresentation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The actual singular weighted source solution and symmetric source operator

The proved H1 reconstruction of the genuine weighted completion defines
its actual scalar L2 value map. Its Hilbert adjoint constructs the unique
source solution for every actual L2 source. The original tensor energy,
source integrability, variational equation and symmetric physical source
operator are derived, rather than supplied as fields. Compact support of
the source is unnecessary for this singular p<2 construction.

The fixed-background upper gradient bound remains an explicit hypothesis;
the nonlinear global critical C1 theorem is not asserted. This module does
not yet construct a distribution kernel or prove local elliptic regularity.
Attribution: Mathlib's Hilbert adjoint/Riesz representation (Apache-2.0),
actual H1/trace infrastructure attributed in the imported modules.
New bridge: Codex AI. Manuscript: source-riesz.
-/

@[expose] public section

set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.SingularSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
  (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)

local notation "hγnonneg" => hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
local notation "M" => SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
local notation "H10" => H¹₀((D.carrier : Set (Space (m + 1))))
local notation "I" => h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)

 def valueMap : (M).toSubmodule →L[ℝ] Source :=
  (wkpCoordinateCLM (baseIndex (m + 1) 1)).comp
    ((h10SubmoduleOn (n := m + 1) (Ω := (D.carrier : Set (Space (m + 1))))).toSubmodule.subtypeL.comp I)

 def sourceOperator : Source →L[ℝ] (M).toSubmodule := by
  letI : CompleteSpace (M).toSubmodule := (M).isClosed.completeSpace_coe
  exact (valueMap D hp hp2 c N hc hN γ a hγm ham hγlo haBound).adjoint

local notation "V" => valueMap D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "R" => sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound

 theorem source_equation (F : Source) (z : (M).toSubmodule) :
    ⟪R F, z⟫_ℝ = ∫ x, F x * (V z) x ∂domainMeasure D.carrier := by
  letI : CompleteSpace (M).toSubmodule := (M).isClosed.completeSpace_coe
  change ⟪(V).adjoint F, z⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp only [RCLike.inner_apply, conj_trivial]
  ring

 theorem source_product_integrable (F : Source) (z : (M).toSubmodule) :
    Integrable (fun x => F x * (V z) x) (domainMeasure D.carrier) := by
  apply (L2.integrable_inner (𝕜 := ℝ) F (V z)).congr
  filter_upwards with x
  simp only [RCLike.inner_apply, conj_trivial]
  ring

 theorem exists_unique_source (F : Source) :
    ∃! z : (M).toSubmodule,
      ∀ w : (M).toSubmodule, ⟪z, w⟫_ℝ =
        ∫ x, F x * (V w) x ∂domainMeasure D.carrier := by
  refine ⟨R F, source_equation D hp hp2 c N hc hN γ a hγm ham hγlo haBound F, ?_⟩
  intro z hz
  have hzero : ⟪z - R F, z - R F⟫_ℝ = 0 := by
    rw [inner_sub_left, hz, source_equation D hp hp2 c N hc hN γ a hγm ham hγlo haBound F, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hzero)

 theorem original_tensor_pairing (z w : (M).toSubmodule) :
    Integrable (fun x => ⟪wkpGradientCLM (I z).val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (I w).val x)⟫_ℝ)
        (domainMeasure D.carrier) ∧
      (∫ x, ⟪wkpGradientCLM (I z).val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM (I w).val x)⟫_ℝ
          ∂domainMeasure D.carrier) = ⟪z, w⟫_ℝ := by
  have heq : (fun x => ⟪z.val x, w.val x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      (fun x => ⟪wkpGradientCLM (I z).val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM (I w).val x)⟫_ℝ) := by
    filter_upwards [h10Representative_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound z,
      h10Representative_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound w,
      hγlo] with x hz hw hγx
    rw [← hz, ← hw]
    exact tensorSqrt_inner p (γ x) hp (lt_of_lt_of_le hc hγx).le (a x) _ _
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) z.val w.val).congr heq, ?_⟩
  change _ = ⟪z.val, w.val⟫_ℝ
  rw [L2.inner_def]
  exact (integral_congr_ae heq).symm

 theorem source_equation_original_tensor (F : Source) (w : (M).toSubmodule) :
    Integrable (fun x => ⟪wkpGradientCLM (I (R F)).val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (I w).val x)⟫_ℝ)
        (domainMeasure D.carrier) ∧
      (∫ x, ⟪wkpGradientCLM (I (R F)).val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM (I w).val x)⟫_ℝ
          ∂domainMeasure D.carrier) =
        ∫ x, F x * (V w) x ∂domainMeasure D.carrier := by
  obtain ⟨hi, heq⟩ := original_tensor_pairing D hp hp2 c N hc hN γ a hγm ham hγlo haBound (R F) w
  exact ⟨hi, heq.trans (source_equation D hp hp2 c N hc hN γ a hγm ham hγlo haBound F w)⟩

 def physicalSourceOperator : Source →L[ℝ] Source := (V).comp R

 theorem physicalSourceOperator_symmetric (F G : Source) :
    ⟪physicalSourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound F, G⟫_ℝ =
      ⟪F, physicalSourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound G⟫_ℝ := by
  letI : CompleteSpace (M).toSubmodule := (M).isClosed.completeSpace_coe
  change ⟪V ((V).adjoint F), G⟫_ℝ = ⟪F, V ((V).adjoint G)⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

 theorem physicalSourceOperator_positive (F : Source) :
    0 ≤ ⟪physicalSourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound F, F⟫_ℝ := by
  letI : CompleteSpace (M).toSubmodule := (M).isClosed.completeSpace_coe
  change 0 ≤ ⟪V ((V).adjoint F), F⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact real_inner_self_nonneg

end WeightedCalderon.SingularSource

end
