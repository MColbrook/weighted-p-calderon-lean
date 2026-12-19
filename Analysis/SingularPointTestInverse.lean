module

public import SingularSmoothSourceReadings
public import SingularTestInverse

/-! The constructed global singular inverse point functional sends the
actual compact regular-test forcing to the test value at every regular
point. Source classes are identified by their true L2 representatives;
then the proved constrained inverse action supplies the point identity.
No global tensor cap or desired point-source law is assumed.
Actual compact-flux/inverse-action proof: Codex AI.
New point-functional bridge: Codex AI. -/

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
local notation "γregular" => smoothPositiveWeight_contDiffOn_regular D γ hγ R (hRreg.trans inter_subset_left)
local notation "noncritical" => (fun x hx => (hRreg hx).2)
local notation "forcing" => uniformTestForcing R hR p γ a γregular haR noncritical
local notation "rsource" => regularTestSource D.carrier (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
  D.bounded (hRreg.trans inter_subset_left)
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR

 theorem regularTestSource_forcing_eq_singularDJTestForcing
    (φ : TestFunctionOn (m+1) R) :
    rsource (forcing φ) = singularDJTestForcing (p := p) D γ a hγ R hR (hRreg.trans inter_subset_left) haR noncritical φ := by
  apply Lp.ext
  exact (regularTestSource_ae D.carrier ⟨R,hR⟩ D.bounded (hRreg.trans inter_subset_left) (forcing φ)).trans
    (localDJForcingLp_ae R (D.carrier : Set (Space (m+1))) hR p γ a γregular haR noncritical φ).symm

 theorem actualSingularSourcePointValue_test_inverse (q : Space (m+1)) (hq : q ∈ R)
    (φ : TestFunctionOn (m+1) R) :
    actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR q hq (forcing φ) = φ.1.toFun q := by
  have hrep := actualSingularSmoothReading_ae D hp hp2 γ a hγ haCont R hR hRreg haR (forcing φ)
  rw [regularTestSource_forcing_eq_singularDJTestForcing D γ a hγ R hR hRreg haR φ] at hrep
  have hclass := GreenSource.actualSingularSource_test_base_ae D hp hp2 γ a hγ haCont R hR
    (hRreg.trans inter_subset_left) haR noncritical φ
  have heq : reading (forcing φ) =ᵐ[SobolevSpace.domainMeasure (m+1) R] φ.1.toFun :=
    hrep.trans (ae_mono (domainMeasure_le (hRreg.trans inter_subset_left)) hclass)
  exact Measure.eqOn_open_of_ae_eq heq hR
    (actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR (forcing φ)).continuousOn
    φ.1.contDiff.continuous.continuousOn hq

end WeightedCalderon.SingularSource
end
