module
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.FiniteExponentCompletion
public import PDE.Spaces.Sobolev.Calculus.Slicing.Normal
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.ZeroTrace
public import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.FirstOrder.TestFunctions
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
import Mathlib.Tactic

/-! Actual odd global test functions yield genuine halfspace zero-trace H1 tests.
The completed geometric trace and its actual supported-core kernel identify
the test space. No test-membership or boundary-density certificate is supplied.
Reuse pinned PDEAtlas Team Apache-2.0 smooth trace, trace-kernel and true odd
test-function calculus. New composition: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem global_test_upper_mem_Wkp0_of_zero_boundary
    {m : ℕ} (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p)
    (phi : GlobalTestFunction m)
    (hz : smoothBoundaryValue phi.1.toFun = 0) :
    globalTestFunctionToUpperW1pLinear m p phi ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := ENNReal.ofReal p)
        (Ω := HalfSpace.upper (m+1)) := by
  apply (traceLp_eq_zero_iff_mem_Wkp0 p hp _).mp
  rw [traceLp_smooth]
  change (smoothBoundaryValue_memLp_ofReal m p phi).toLp
    (smoothBoundaryValue phi.1.toFun) = 0
  simp only [hz, MemLp.toLp_zero]

theorem smooth_supported_core_mem_congr_exponent
    {n k : ℕ} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {Omega : Set (EuclideanSpace ℝ (Fin n))} (hpq : p = q)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f)
    (hu : mkWkpSpaceOnOfContDiff (n := n) (k := k) (p := p)
      (Ω := Omega) f hf hfc ∈ wkp0SubmoduleOn) :
    mkWkpSpaceOnOfContDiff (n := n) (k := k) (p := q)
      (Ω := Omega) f hf hfc ∈ wkp0SubmoduleOn := by
  subst q
  exact hu

theorem actual_odd_test_upper_mem_H10
    {m : ℕ}
    (phi : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤) :
    let psi := SobolevSpace.Extension.GraphSpace.HalfSpace.oddPartTestFunction
      (n := m+1) phi
    mkWkpSpaceOnOfContDiff (n := m+1) (k := 1) (p := (2 : ENNReal))
      (Ω := HalfSpace.upper (m+1)) psi.toFun psi.contDiff psi.hasCompactSupport ∈
      wkp0SubmoduleOn := by
  intro psi
  letI : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  let Psi : GlobalTestFunction m := ⟨psi, subset_univ _⟩
  have hz : smoothBoundaryValue Psi.1.toFun = 0 := by
    funext y
    change psi.toFun (joinTangentialNormal (y,0)) = 0
    apply SobolevSpace.Extension.GraphSpace.HalfSpace.oddPartTestFunction_zero_on_boundary
    change (joinTangentialNormal (y,(0 : ℝ))) (Fin.last m) = 0
    simp
  have hm := global_test_upper_mem_Wkp0_of_zero_boundary (2 : ℝ)
    (by norm_num) Psi hz
  rw [globalTestFunctionToUpperW1pLinear_eq_mk] at hm
  exact smooth_supported_core_mem_congr_exponent (p := ENNReal.ofReal (2 : ℝ))
    (q := (2 : ENNReal)) (by norm_num) psi.toFun psi.contDiff psi.hasCompactSupport hm

end WeightedCalderon.CriticalRegularity
