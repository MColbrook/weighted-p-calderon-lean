module

public import OriginalBoundaryQuadraticValue
public import LocalNonlinearDNEnergyVariation
public import SourceBoundaryC2NativeLine

/-!
# Full actual C2,alpha DN germs give the literal fixed-datum flux/Q data

The canonical quadratic scalar is the actual two-sided punctured reduced-energy
quotient defined in OriginalBoundaryQuadraticValue.  Eventual affine-line DN
equality gives eventual equality of the actual quotient FUNCTIONS.  Filter.map
congruence then proves equality of their canonical limUnder values.  No weak
state, gradient bound, noncritical window or limit-existence certificate is input
to this implication; equality with the actual variational minima is proved
separately in the imported source.

The source theorem covers EVERY ambient smooth direction, hence every genuine
smooth boundary direction via the already proved compact ambient realization.
It uses the full actual C2,alpha space and ENTIRE fractional-trace dual.
Attribution: existing actual boundary/energy/line bridges and Mathlib Filter
congruence (Apache-2.0).  New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.WeakProblem

open Set Filter MeasureTheory EllipticPdes
open scoped ContDiff Topology ENNReal InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1≤ENNReal.ofReal p)]
local notation "X" => Space (m+1)

/-- Equality is proved from actual equality of the mapped punctured filters;
no existence of either quadratic limit is assumed in this transfer lemma. -/
theorem nonlinearBoundaryQuadraticValue_eq_of_eventual_affine_line_nonlinearDN_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ1 γ2 : X → ℝ) (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (F H : BoundaryData D p)
    (hDN : ∀ᶠ t : ℝ in 𝓝 0,
      nonlinearDN D hn hp γ1 hγ1 (F+t • H)=
        nonlinearDN D hn hp γ2 hγ2 (F+t • H)) :
    nonlinearBoundaryQuadraticValue D hn hp γ1 hγ1 F H=
      nonlinearBoundaryQuadraticValue D hn hp γ2 hγ2 F H := by
  obtain ⟨hDN0,hEnergy⟩ :=
    nonlinearBoundaryEnergy_affine_line_eq_of_eventual_nonlinearDN_eq
      D hn hp γ1 γ2 hγ1 hγ2 F H hDN
  have hQuotient : (fun t : ℝ => (2/t^2)*
      (nonlinearBoundaryEnergy D hn hp γ1 hγ1 (F+t • H)-
        nonlinearBoundaryEnergy D hn hp γ1 hγ1 F-
          t*nonlinearDN D hn hp γ1 hγ1 F H)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ => (2/t^2)*
      (nonlinearBoundaryEnergy D hn hp γ2 hγ2 (F+t • H)-
        nonlinearBoundaryEnergy D hn hp γ2 hγ2 F-
          t*nonlinearDN D hn hp γ2 hγ2 F H)) := by
    filter_upwards [hEnergy.filter_mono nhdsWithin_le_nhds] with t ht
    dsimp only [nonlinearBoundaryEnergy] at *
    rw [ht,hDN0]
  unfold nonlinearBoundaryQuadraticValue Filter.limUnder
  exact congrArg (fun μ : Filter ℝ => μ.lim) (Filter.map_congr hQuotient)

/-- The genuine full boundary C2,alpha germ implies fixed-f0 DN equality and
canonical quadratic-value equality for EVERY actual smooth direction. -/
theorem source_C2_DN_germ_original_flux_and_quadratic_values
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ1 γ2 : X → ℝ) (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (α : ℝ) (hα0 : 0<α) (hα1 : α<1)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U : Set (SourceBoundaryC2Holder D α)) (hU : IsOpen U)
    (hf : sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0∈U)
    (hDN : ∀ v∈U,
      nonlinearDN D hn hp γ1 hγ1 (sourceBoundaryC2NativeDatum D hp α v)=
        nonlinearDN D hn hp γ2 hγ2 (sourceBoundaryC2NativeDatum D hp α v)) :
    nonlinearDN D hn hp γ1 hγ1 (originalSmoothBoundaryDatum D hp f0 hf0)=
      nonlinearDN D hn hp γ2 hγ2 (originalSmoothBoundaryDatum D hp f0 hf0) ∧
    ∀ (H : X → ℝ) (hH : ContDiff ℝ ∞ H),
      nonlinearBoundaryQuadraticValue D hn hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp f0 hf0)
        (originalSmoothBoundaryDatum D hp H hH)=
      nonlinearBoundaryQuadraticValue D hn hp γ2 hγ2
        (originalSmoothBoundaryDatum D hp f0 hf0)
        (originalSmoothBoundaryDatum D hp H hH) := by
  constructor
  · have h0 := hDN (sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0) hf
    simpa only [sourceBoundaryC2NativeDatum_of_smoothAmbient] using h0
  · intro H hH
    apply nonlinearBoundaryQuadraticValue_eq_of_eventual_affine_line_nonlinearDN_eq
      D hn hp γ1 γ2 hγ1 hγ2
    exact source_C2_DN_germ_original_native_additive_line
      D hn hp γ1 γ2 hγ1 hγ2 α hα0 hα1 f0 hf0 U hU hf hDN H hH

end WeightedCalderon.WeakProblem
