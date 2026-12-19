module

public import SingularCompletionRepresentation

/-! The singular energy completion is exactly the literal finite-energy
H1-zero-trace class with the actual zero-gradient critical constraint. Both
directions are derived using actual Sobolev graph correspondences. This
provides the genuine test class for the subsequent weighted source equation.
New bridge: Codex AI; H1/trace/exponent proofs
are reused with attribution from the imported modules. -/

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
local notation "M" => SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
local notation "H10" => H¹₀((D.carrier : Set (Space (m + 1))))
local notation "I" => h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound

 theorem exists_completion_of_finite_energy_H10
    (W : H10)
    (hcrit : ∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → wkpGradientCLM W.val x = 0)
    (hQ : Integrable (fun x => ⟪wkpGradientCLM W.val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ)
        (domainMeasure D.carrier)) :
    ∃ z : (M).toSubmodule, I z = W := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  obtain ⟨V, hVvalue, hVgrad⟩ := exists_graph_of_H10 (Ω := D.carrier) hp hp2.le W
  have hcritV : ∀ᵐ x ∂domainMeasure D.carrier,
      a x = 0 → graphGradient (Ω := D.carrier) (p := p) V x = 0 := by
    filter_upwards [hcrit, hVgrad] with x hc0 hv hax
    exact hv.trans (hc0 hax)
  have hQV : Integrable (fun x => ⟪graphGradient (Ω := D.carrier) (p := p) V x,
      fluxDerivative p (γ x) (a x) (graphGradient (Ω := D.carrier) (p := p) V x)⟫_ℝ)
        (domainMeasure D.carrier) := by
    apply hQ.congr
    filter_upwards [hVgrad] with x hx
    rw [hx]
  have hV : SingularRecovery.IsAdmissible γ a
      (0 : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier)) V := by
    simpa only [SingularRecovery.IsAdmissible, zero_add, graphGradient, domainMeasure] using And.intro hcritV hQV
  let V0 : Z := ⟨V, hV⟩
  let z := gradientEmbedding D hp c hc γ a hγm ham hγlo V0
  refine ⟨z, ?_⟩
  change I (gradientEmbedding D hp c hc γ a hγm ham hγlo V0) = W
  rw [h10Representative_on_generator]
  apply Subtype.ext
  apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
  apply Lp.ext
  filter_upwards [(zeroH10Lift_spec D hp hp2 c N hc hN γ a hγm ham hγlo haBound V0).1,
    hVvalue] with x hx hv
  exact hx.trans hv

 theorem range_h10Representative (W : H10) :
    W ∈ Set.range I ↔
      (∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → wkpGradientCLM W.val x = 0) ∧
        Integrable (fun x => ⟪wkpGradientCLM W.val x,
          fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ)
            (domainMeasure D.carrier) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨h10Representative_critical D hp hp2 c N hc hN γ a hγm ham hγlo haBound z,
      h10Representative_finite_energy D hp hp2 c N hc hN γ a hγm ham hγlo haBound z⟩
  · rintro ⟨hcrit, hQ⟩
    exact exists_completion_of_finite_energy_H10 D hp hp2 c N hc hN γ a hγm ham hγlo haBound W hcrit hQ

end WeightedCalderon.SingularSource

end
