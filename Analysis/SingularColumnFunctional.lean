module

public import SingularGreenLocalIntegrability
public import CompactColumnFunctionals

/-! Actual global singular kernel columns define positive linear
functionals on compact smooth regular-set sources. Their difference
from the constructed actual inverse point functional is a scalar point
residual, and actual local L1 controls uniformly bounded shrinking
sources. No point law or L2 row at the pole is assumed.
New proof: Codex AI. -/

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
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "point" => actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR

 def actualSingularGreenColumnIntegral (q : Space (m+1)) (hq : q ∈ R) :
    SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1))) →ₗ[ℝ] ℝ :=
  compactColumnIntegral D.carrier ⟨R,hR⟩ (hRreg.trans inter_subset_left) (fun y => Kern (q,y))
    (actualSingularGreenKernel_integrable_on_compact D hp hp2 γ a hγ haCont R hR hRreg haR q hq)

local notation "column" => actualSingularGreenColumnIntegral D hp hp2 γ a hγ haCont R hR hRreg haR

 theorem actualSingularGreenColumnIntegral_nonnegative (q : Space (m+1)) (hq : q ∈ R)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) (hφ : ∀ x ∈ R, 0 ≤ φ x) :
    0 ≤ column q hq φ :=
  compactColumnIntegral_nonnegative D.carrier ⟨R,hR⟩ (hRreg.trans inter_subset_left) (fun y => Kern (q,y))
    (actualSingularGreenKernel_integrable_on_compact D hp hp2 γ a hγ haCont R hR hRreg haR q hq)
    (fun y => actualSingularGreenKernel_nonnegative D hp hp2 γ a hγ haCont R hR hRreg haR (q,y)) φ hφ

 theorem actualSingularSourcePointValue_residual_eq_mul_value (q : Space (m+1)) (hq : q ∈ R)
    (η : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) (hηq : η q = 1)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    point q hq φ - column q hq φ = φ q * (point q hq η - column q hq η) := by
  exact positive_source_residual_eq_mul_value (point q hq) (column q hq)
    (actualSingularSourcePointValue_nonnegative D hp hp2 γ a hγ haCont R hR hRreg haR q hq)
    (actualSingularGreenColumnIntegral_nonnegative D hp hp2 γ a hγ haCont R hR hRreg haR q hq)
    q hq (fun ψ hψ => (actualSingularGreenKernel_off_pole_source D hp hp2 γ a hγ haCont R hR hRreg haR q hq ψ hψ).2.symm)
    η hηq φ

 theorem actualSingularGreenColumnIntegral_tendsto_zero (q : Space (m+1)) (hq : q ∈ R)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (f : ℕ → SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1))))
    (hfs : ∀ k, tsupport (f k : Space (m+1) → ℝ) ⊆ K)
    (B : ℝ) (hbound : ∀ k y, |f k y| ≤ B)
    (hzero : ∀ y ≠ q, ∀ᶠ k : ℕ in atTop, f k y = 0) :
    Tendsto (fun k => column q hq (f k)) atTop (𝓝 0) :=
  compactColumnIntegral_tendsto_zero D.carrier ⟨R,hR⟩ (hRreg.trans inter_subset_left) (fun y => Kern (q,y))
    (actualSingularGreenKernel_integrable_on_compact D hp hp2 γ a hγ haCont R hR hRreg haR q hq)
    q K hK hKR f hfs B hbound hzero

end WeightedCalderon.SingularSource
end
