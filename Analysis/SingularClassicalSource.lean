module

public import ClassicalTensorSource
public import SingularSmoothSourceReadings

/-! The genuine smooth representative of the global constrained singular
source solution satisfies the literal inhomogeneous DJ divergence equation
at every point of the actual open regular region. The actual compact-test
source equation, true graph restriction and actual representative gradient
identify it; no classical PDE certificate or uniform lower gradient band
is an input. Fixed-background continuity/smoothness remain explicit.
New proof: Codex AI. Dimension two is retained. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
local notation "S0" => actualSingularSourceH1 D hp hp2 γ a hγ haCont
local notation "rsource" => regularTestSource D.carrier (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
  D.bounded (hRreg.trans inter_subset_left)
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR

 theorem actualSingularSmoothReading_classical_source
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    ∀ x ∈ R, -(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (reading φ) z) i) x) = φ x := by
  have hRΩ : R ⊆ (D.carrier : Set (Space (m+1))) := hRreg.trans inter_subset_left
  have hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ R := by
    obtain ⟨O,hΩO,hγO⟩ := hγ.1
    exact hγO.mono (fun x hx => hΩO (subset_closure (hRΩ hx)))
  let uR := restrictCLM hR.measurableSet hRΩ (S0 (rsource φ))
  have hv := actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR φ
  have hrep : reading φ =ᵐ[SobolevSpace.domainMeasure (m+1) R]
      (wkpBaseCoordinateCLM uR : Space (m+1) → ℝ) := by
    change reading φ =ᵐ[SobolevSpace.domainMeasure (m+1) R]
      (restrictDerivLp hRΩ (wkpBaseCoordinateCLM (S0 (rsource φ))) : Space (m+1) → ℝ)
    exact (actualSingularSmoothReading_ae D hp hp2 γ a hγ haCont R hR hRreg haR φ).trans
      (restrictDerivLp_apply_ae hRΩ (wkpBaseCoordinateCLM (S0 (rsource φ)))).symm
  have htested := LinearizedLocal.tested_tensor_of_global_state D.carrier R hR hRΩ p γ a
    (rsource φ) (S0 (rsource φ))
    (fun ψ hs => (actualSingularSource_smoothTest D hp hp2 γ a hγ haCont (rsource φ) ψ
      (fun x hx => (hRreg (hs hx)).2)).2.2)
  have hF : (restrictDerivLp hRΩ (rsource φ) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) R] (φ : Space (m+1) → ℝ) :=
    (restrictDerivLp_apply_ae hRΩ (rsource φ)).trans
      (ae_mono (domainMeasure_le hRΩ) (regularTestSource_ae D.carrier ⟨R,hR⟩ D.bounded hRΩ φ))
  apply LinearizedLocal.classical_linearized_negative_divergence_eq_source_of_tested_tensor R hR p γ a
    hγR haR (fun x hx => (hRreg hx).2)
    uR (reading φ) φ hv hrep φ.continuous.continuousOn
  intro ψ
  exact (htested ψ).trans (integral_congr_ae (hF.mono fun x hx => congrArg (fun z : ℝ => z * ψ.1.toFun x) hx))

end WeightedCalderon.SingularSource
end
