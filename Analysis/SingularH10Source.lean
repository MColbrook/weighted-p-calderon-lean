module

public import SingularSourceProblem
public import SingularFormRange

/-! Unique actual singular source solutions in the literal H1-zero-trace
finite-energy class, with the original tensor and genuine Bochner source
integrals. The Hilbert closure and this physical test class are identified
by proved theorems, not assumed as a PDE bridge. Compact support of an L2
source is unnecessary here. Global critical-set C1 regularity, the p>2
anchored estimate, and Green-kernel regularity remain separate.
New bridge: Codex AI. -/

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

 def IsH10SourceSolution (D : SmoothBoundedDomain (m + 1)) (p : ℝ)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (F : Lp ℝ 2 (domainMeasure D.carrier))
    (U : H¹₀((D.carrier : Set (Space (m + 1))))) : Prop :=
    (∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → wkpGradientCLM U.val x = 0) ∧
      Integrable (fun x => ⟪wkpGradientCLM U.val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x)⟫_ℝ)
          (domainMeasure D.carrier) ∧
      ∀ W : H¹₀((D.carrier : Set (Space (m + 1)))),
        (∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → wkpGradientCLM W.val x = 0) →
        Integrable (fun x => ⟪wkpGradientCLM W.val x,
          fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ)
            (domainMeasure D.carrier) →
        Integrable (fun x => ⟪wkpGradientCLM U.val x,
          fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ)
            (domainMeasure D.carrier) ∧
          (∫ x, ⟪wkpGradientCLM U.val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ
              ∂domainMeasure D.carrier) =
            ∫ x, F x * (wkpCoordinateCLM (baseIndex (m + 1) 1) W.val) x
              ∂domainMeasure D.carrier

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
  (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)

local notation "hγnonneg" => hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
local notation "M" => SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
local notation "I" => h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "R" => sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound

 theorem h10SourceSolution (F : Lp ℝ 2 (domainMeasure D.carrier)) :
    IsH10SourceSolution D p γ a F (I (R F)) := by
  refine ⟨h10Representative_critical D hp hp2 c N hc hN γ a hγm ham hγlo haBound (R F),
    h10Representative_finite_energy D hp hp2 c N hc hN γ a hγm ham hγlo haBound (R F), ?_⟩
  intro W hcW hQW
  obtain ⟨w, hw⟩ := exists_completion_of_finite_energy_H10 D hp hp2 c N hc hN γ a hγm ham hγlo haBound W hcW hQW
  have h := source_equation_original_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound F w
  change Integrable (fun x => ⟪wkpGradientCLM (I (R F)).val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (I w).val x)⟫_ℝ) (domainMeasure D.carrier) ∧
    (∫ x, ⟪wkpGradientCLM (I (R F)).val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (I w).val x)⟫_ℝ ∂domainMeasure D.carrier) =
      ∫ x, F x * (wkpCoordinateCLM (baseIndex (m + 1) 1) (I w).val) x ∂domainMeasure D.carrier at h
  rw [hw] at h
  exact h

include hp hp2 c N hc hN hγm ham hγlo haBound in
 theorem exists_unique_H10_source (F : Lp ℝ 2 (domainMeasure D.carrier)) :
    ∃! U : H¹₀((D.carrier : Set (Space (m + 1)))), IsH10SourceSolution D p γ a F U := by
  refine ⟨I (R F), h10SourceSolution D hp hp2 c N hc hN γ a hγm ham hγlo haBound F, ?_⟩
  intro U hU
  obtain ⟨z, hz⟩ := exists_completion_of_finite_energy_H10 D hp hp2 c N hc hN γ a hγm ham hγlo haBound U hU.1 hU.2.1
  have hpz (w : (M).toSubmodule) : ⟪z, w⟫_ℝ =
      ∫ x, F x * (valueMap D hp hp2 c N hc hN γ a hγm ham hγlo haBound w) x ∂domainMeasure D.carrier := by
    have hs := hU.2.2 (I w)
      (h10Representative_critical D hp hp2 c N hc hN γ a hγm ham hγlo haBound w)
      (h10Representative_finite_energy D hp hp2 c N hc hN γ a hγm ham hγlo haBound w)
    rw [← hz] at hs
    exact (original_tensor_pairing D hp hp2 c N hc hN γ a hγm ham hγlo haBound z w).2.symm.trans hs.2
  have hzr : z = R F := (exists_unique_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound F).unique
    hpz (source_equation D hp hp2 c N hc hN γ a hγm ham hγlo haBound F)
  exact hz.symm.trans (congrArg (fun q => I q) hzr)

end WeightedCalderon.SingularSource

end
