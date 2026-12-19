module

public import SingularL2Coercivity
public import SingularQuadraticParallelogram
public import WeakH10Upgrade
public import GraphTrace
public import TraceToGraph

/-!
# Actual H1-zero-trace membership of singular finite-energy variations

The fixed-background gradient bound is explicitly displayed here. Actual
singular ellipticity gives genuine L2 gradients; the separately proved
truncation/Poincare/Fatou theorem gives genuine L2 values and genuine zero
trace at exponent two. The conclusion is actual H₀¹ membership, not a field
asserting that membership. The nonlinear regularity theorem supplying the
fixed-background bound remains an explicit separate obligation.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

set_option backward.isDefEq.respectTransparency false in
theorem singular_admissible_memW12_hasZeroTrace
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (c M : ℝ) (hc : 0 < c) (hM : 0 < M)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ M)
    (G : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hG : SingularRecovery.IsAdmissible γ a G (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))))
    (V : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))) (hV : SingularRecovery.IsAdmissible γ a G V) :
    MemW1p D.carrier 2 (graphValue (Ω := D.carrier) (p := p) V) (graphGradient (Ω := D.carrier) (p := p) V) ∧
      HasZeroTrace D.carrier 2 (graphValue (Ω := D.carrier) (p := p) V) (graphGradient (Ω := D.carrier) (p := p) V) := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  have hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  have hVz : SingularRecovery.IsAdmissible γ a (0 : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier)) V := by
    simpa only [sub_self, sub_zero] using SingularRecovery.isAdmissible_sub hp γ a hγm ham hγnonneg G G V 0 hV hG
  have hcrit : ∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → graphGradient (Ω := D.carrier) (p := p) V x = 0 := by
    simpa only [zero_add, graphGradient, domainMeasure] using hVz.1
  have hQ : Integrable (fun x => ⟪graphGradient (Ω := D.carrier) (p := p) V x, fluxDerivative p (γ x) (a x) (graphGradient (Ω := D.carrier) (p := p) V x)⟫_ℝ)
      (domainMeasure D.carrier) := by
    simpa only [zero_add, graphGradient, domainMeasure] using hVz.2
  have hg2 : MemLp (graphGradient (Ω := D.carrier) (p := p) V) 2 (domainMeasure D.carrier) :=
    memLp_two_of_singular_quadratic p c M hp hp2 hc hM γ a (graphGradient (Ω := D.carrier) (p := p) V)
      (Lp.memLp (DirichletGraph.vectorGradient V)).aestronglyMeasurable hγlo haBound hcrit hQ
  have hg2' : MemLp (graphGradient (Ω := D.carrier) (p := p) V) (ENNReal.ofReal (2 : ℝ)) (domainMeasure D.carrier) := by
    simpa only [ENNReal.ofReal_ofNat] using hg2
  exact memW12_hasZeroTrace_of_gradient_memLp_two hp2.le D.bounded (graph_memW1p (Ω := D.carrier) hp V) (graph_hasZeroTrace (Ω := D.carrier) hp V) hg2'

set_option backward.isDefEq.respectTransparency false in
theorem singular_admissible_exists_H10
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (c M : ℝ) (hc : 0 < c) (hM : 0 < M)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ M)
    (G : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hG : SingularRecovery.IsAdmissible γ a G (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))))
    (V : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))) (hV : SingularRecovery.IsAdmissible γ a G V) :
    ∃ W : H¹₀((D.carrier : Set (Space (m + 1)))),
      (wkpCoordinateCLM (baseIndex (m + 1) 1) W.val : Space (m + 1) → ℝ) =ᵐ[domainMeasure D.carrier] graphValue (Ω := D.carrier) (p := p) V := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  obtain ⟨hu2, hz2⟩ := singular_admissible_memW12_hasZeroTrace D hp hp2 c M hc hM γ a hγm ham hγlo haBound G hG V hV
  exact exists_H10_of_gradient_memLp_two (p := 2) le_rfl D.bounded hu2 hz2 hu2.gradient_memLp

end WeightedCalderon.WeakProblem

end
