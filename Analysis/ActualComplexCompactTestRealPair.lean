module
public import ActualComplexCompactTestL2Norm
/-! Exact complexification of genuine scalar compact tests, with actual L2
Pythagoras and the actual real inner product. These maps preserve the full
complex carrier used by the partial Fourier argument. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def actualComplexTestOfRealPair (v w : SmoothTest Ω) :
    TestFunction Ω ℂ (⊤ : ℕ∞) :=
  TestFunction.postcompCLM Complex.ofRealCLM v+
    Complex.I • TestFunction.postcompCLM Complex.ofRealCLM w

theorem actualComplexTestOfRealPair_re (v w : SmoothTest Ω) :
    TestFunction.postcompCLM Complex.reCLM (actualComplexTestOfRealPair v w)=v := by
  ext x
  simp [actualComplexTestOfRealPair]

theorem actualComplexTestOfRealPair_im (v w : SmoothTest Ω) :
    TestFunction.postcompCLM Complex.imCLM (actualComplexTestOfRealPair v w)=w := by
  ext x
  simp [actualComplexTestOfRealPair]

theorem actualComplexTestOfRealPair_reconstruction
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    actualComplexTestOfRealPair
      (TestFunction.postcompCLM Complex.reCLM v)
      (TestFunction.postcompCLM Complex.imCLM v)=v := by
  ext x
  apply Complex.ext <;> simp [actualComplexTestOfRealPair]

theorem actualComplexTestOfRealPair_norm_sq (v w : SmoothTest Ω) :
    ‖actualComplexTestToL2 (actualComplexTestOfRealPair v w)‖^2=
      ‖toL2 v‖^2+‖toL2 w‖^2 := by
  rw [actualComplexTestToL2_norm_sq,
    actualComplexTestOfRealPair_re,actualComplexTestOfRealPair_im]

theorem actualComplexTestToL2_real_inner
    (v w : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    inner ℝ (actualComplexTestToL2 v) (actualComplexTestToL2 w)=
      pairing (TestFunction.postcompCLM Complex.reCLM v)
        (TestFunction.postcompCLM Complex.reCLM w)+
      pairing (TestFunction.postcompCLM Complex.imCLM v)
        (TestFunction.postcompCLM Complex.imCLM w) := by
  let vr : SmoothTest Ω := TestFunction.postcompCLM Complex.reCLM v
  let vi : SmoothTest Ω := TestFunction.postcompCLM Complex.imCLM v
  let wr : SmoothTest Ω := TestFunction.postcompCLM Complex.reCLM w
  let wi : SmoothTest Ω := TestFunction.postcompCLM Complex.imCLM w
  rw [L2.inner_def]
  change (∫ x : Space n,inner ℝ (actualComplexTestToL2 v x)
    (actualComplexTestToL2 w x))=pairing vr wr+pairing vi wi
  calc
    _=∫ x : Space n,vr x*wr x+vi x*wi x := by
      apply integral_congr_ae
      filter_upwards [actualComplexTestToL2_coe_ae v,
        actualComplexTestToL2_coe_ae w] with x hx hy
      rw [hx,hy]
      change inner ℝ (v x) (w x)=(v x).re*(w x).re+(v x).im*(w x).im
      rw [Complex.inner]
      simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    _=_ := integral_add (pairing_integrable vr wr) (pairing_integrable vi wi)

end WeightedCalderon.CompactTest
end
