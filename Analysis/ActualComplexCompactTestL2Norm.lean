module
public import CompactTestL2
public import Mathlib.Analysis.Complex.Basic
/-! Actual complex compact tests and their genuine Lebesgue L2 norm.
The full complex norm is exactly the sum of the squared real/imaginary
L2 norms, rather than a product maximum norm. Codex AI; Mathlib
compact-support MemLp and the genuine L2 inner product are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def actualComplexTestToL2 (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    Lp ℂ 2 (volume : Measure (Space n)) :=
  (v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport).toLp
    (v : Space n→ℂ)

theorem actualComplexTestToL2_coe_ae (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    (actualComplexTestToL2 v : Space n→ℂ)=ᵐ[volume] (v : Space n→ℂ) :=
  (v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport).coeFn_toLp

theorem actualComplexTestToL2_norm_sq (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    ‖actualComplexTestToL2 v‖^2=
      ‖toL2 (TestFunction.postcompCLM Complex.reCLM v)‖^2+
      ‖toL2 (TestFunction.postcompCLM Complex.imCLM v)‖^2 := by
  let vr : SmoothTest Ω := TestFunction.postcompCLM Complex.reCLM v
  let vi : SmoothTest Ω := TestFunction.postcompCLM Complex.imCLM v
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,toL2_norm_sq,toL2_norm_sq]
  change (∫ x : Space n,inner ℝ (actualComplexTestToL2 v x)
    (actualComplexTestToL2 v x))=pairing vr vr+pairing vi vi
  calc
    _=∫ x : Space n,vr x*vr x+vi x*vi x := by
      apply integral_congr_ae
      filter_upwards [actualComplexTestToL2_coe_ae v] with x hx
      rw [real_inner_self_eq_norm_sq,hx]
      change ‖v x‖^2=(v x).re*(v x).re+(v x).im*(v x).im
      exact RCLike.norm_sq_eq_def
    _=_ := integral_add (pairing_integrable vr vr) (pairing_integrable vi vi)

end WeightedCalderon.CompactTest
end
