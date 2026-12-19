module

public import SingularFormLift
public import ClosedPointwiseMultiplier

/-!
# Every singular completion element is its actual finite-energy H1 field

The H1 reconstruction of the genuine weighted-gradient closure has the
literal tensor gradient represented by that closure element. This is proved
by simultaneous strong L2 subsequences and pointwise continuity of the
actual square-root tensor; its global multiplier need not be bounded.
The literal zero-gradient critical-set condition is also closed. Thus no
H1 membership, critical constraint or finite weighted energy is assumed of
a completion element. The fixed background upper bound remains explicit.

New bridge: Codex AI. Mathlib's Lp subsequence
and dense-extension proofs and the attributed actual H1 upgrade are reused.
Source: the singular Hilbert form and local-source-kernels theorem.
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
local notation "Z" => SingularCompletion.zeroFormSubmodule hp γ a hγm ham hγnonneg
local notation "T" => SingularCompletion.zeroWeightedGradient hp γ a hγm ham hγnonneg
local notation "M" => SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
local notation "H10" => H¹₀((D.carrier : Set (Space (m + 1))))
local notation "I" => h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "e" => gradientEmbedding D hp c hc γ a hγm ham hγlo
local notation "f" => zeroH10Linear D hp hp2 c N hc hN γ a hγm ham hγlo haBound

 theorem exists_generator_sequence (z : (M).toSubmodule) :
    ∃ V : ℕ → Z, Tendsto (fun j => e (V j)) atTop (𝓝 z) := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
    (gradientEmbedding_denseRange D hp c hc γ a hγm ham hγlo z)
  choose V hV using hv
  refine ⟨V, ?_⟩
  convert ht using 1
  funext j
  exact hV j

 theorem h10Representative_tensor (z : (M).toSubmodule) :
    (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (I z).val x))
      =ᵐ[domainMeasure D.carrier] (z.val : Space (m + 1) → Space (m + 1)) := by
  obtain ⟨V, hV⟩ := exists_generator_sequence D hp c hc γ a hγm ham hγlo z
  have hU : Tendsto (fun j => f (V j)) atTop (𝓝 (I z)) := by
    have hi := ((I).continuous.tendsto z).comp hV
    simpa only [Function.comp_def, h10Representative_on_generator] using hi
  let B : H10 →L[ℝ] Lp (Space (m + 1)) 2 (domainMeasure D.carrier) :=
    wkpGradientCLM.comp (h10SubmoduleOn (n := m + 1)
      (Ω := (D.carrier : Set (Space (m + 1))))).toSubmodule.subtypeL
  have hG : Tendsto (fun j => B (f (V j))) atTop (𝓝 (B (I z))) :=
    (B.continuous.tendsto (I z)).comp hU
  have hT : Tendsto (fun j => T (V j)) atTop (𝓝 z.val) :=
    (continuous_subtype_val.tendsto z).comp hV
  have hrel (j : ℕ) :
      (fun x => tensorSqrt p (γ x) (a x) (B (f (V j)) x)) =ᵐ[domainMeasure D.carrier]
        (T (V j) : Space (m + 1) → Space (m + 1)) := by
    filter_upwards [(zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound (V j)).2,
      SingularCompletion.coeFn_zeroWeightedGradient hp γ a hγm ham hγnonneg (V j)] with x hg ht
    exact (congrArg (fun b => tensorSqrt p (γ x) (a x) b) hg).trans ht.symm
  exact PointwiseClosed.ae_multiplier_of_tendsto_Lp
    (fun x => tensorSqrt p (γ x) (a x)) (fun j => B (f (V j)))
      (fun j => T (V j)) (B (I z)) z.val hG hT hrel

 theorem h10Representative_critical (z : (M).toSubmodule) :
    ∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → wkpGradientCLM (I z).val x = 0 := by
  obtain ⟨V, hV⟩ := exists_generator_sequence D hp c hc γ a hγm ham hγlo z
  have hU : Tendsto (fun j => f (V j)) atTop (𝓝 (I z)) := by
    have hi := ((I).continuous.tendsto z).comp hV
    simpa only [Function.comp_def, h10Representative_on_generator] using hi
  let B : H10 →L[ℝ] Lp (Space (m + 1)) 2 (domainMeasure D.carrier) :=
    wkpGradientCLM.comp (h10SubmoduleOn (n := m + 1)
      (Ω := (D.carrier : Set (Space (m + 1))))).toSubmodule.subtypeL
  have hG : Tendsto (fun j => B (f (V j))) atTop (𝓝 (B (I z))) :=
    (B.continuous.tendsto (I z)).comp hU
  have hcrit (j : ℕ) : ∀ᵐ x ∂domainMeasure D.carrier,
      x ∈ {y | a y = 0} → B (f (V j)) x = 0 := by
    have hcV : ∀ᵐ x ∂domainMeasure D.carrier,
        a x = 0 → graphGradient (Ω := D.carrier) (p := p) (V j).val x = 0 := by
      simpa only [SingularRecovery.IsAdmissible, zero_add, graphGradient, domainMeasure] using (V j).property.1
    filter_upwards [(zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound (V j)).2,
      hcV] with x hg hc0 hax
    exact hg.trans (hc0 hax)
  exact PointwiseClosed.ae_zero_on_set_of_tendsto_Lp {x | a x = 0}
    (fun j => B (f (V j))) (B (I z)) hG hcrit

 theorem h10Representative_finite_energy (z : (M).toSubmodule) :
    Integrable (fun x => ⟪wkpGradientCLM (I z).val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (I z).val x)⟫_ℝ)
        (domainMeasure D.carrier) := by
  apply (L2.integrable_inner (𝕜 := ℝ) z.val z.val).congr
  filter_upwards [h10Representative_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound z,
    hγlo] with x hx hγx
  rw [← hx]
  exact tensorSqrt_inner p (γ x) hp (lt_of_lt_of_le hc hγx).le (a x) _ _

 theorem h10Representative_energy (z : (M).toSubmodule) :
    (∫ x, ⟪wkpGradientCLM (I z).val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (I z).val x)⟫_ℝ
        ∂domainMeasure D.carrier) = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change _ = ⟪z.val, z.val⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h10Representative_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound z,
    hγlo] with x hx hγx
  rw [← hx]
  exact (tensorSqrt_inner p (γ x) hp (lt_of_lt_of_le hc hγx).le (a x) _ _).symm

 theorem h10Representative_injective : Function.Injective I := by
  intro z w hzw
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h10Representative_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound z,
    h10Representative_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound w]
      with x hz hw
  rw [← hz, ← hw, hzw]

end WeightedCalderon.SingularSource

end
