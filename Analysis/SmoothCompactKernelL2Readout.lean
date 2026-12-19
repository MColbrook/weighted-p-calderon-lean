module
public import CompactFamilyLp
public import Mathlib.MeasureTheory.Function.L2Space
public import SmoothBoundaryLiftEquation

/-! Actual all-order smooth readings of a compact smooth kernel against
EVERY rough L2 source for an arbitrary finite Borel measure. True L2 row
classes are constructed and identified AE. The already proved all-orders
compact Lp family theorem, followed by a genuine real Riesz functional,
gives ambient infinity smoothness without differentiating the rough source.
Literal integrability and the integral reading are proved by true L2
pairing. No reading/smoothness certificate or point evaluation of an
arbitrary L2 class is supplied. New Codex AI
assembly, reusing Palomar AI's independently reviewed CompactFamilyLp,
pinned PDEAtlas compact curry and Mathlib Hilbert/Lp calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

 def smoothCompactKernelRow
    (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (K : Space n × Space n → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (x : Space n) : Lp ℝ 2 μ :=
  ((hK.prod_right_slice x).continuous.memLp_of_hasCompactSupport (hKc.prod_right_slice x)).toLp _

 theorem smoothCompactKernelRow_ae
    (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (K : Space n × Space n → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (x : Space n) :
    (smoothCompactKernelRow μ K hK hKc x : Space n → ℝ)=ᵐ[μ] fun y => K (x,y) :=
  ((hK.prod_right_slice x).continuous.memLp_of_hasCompactSupport (hKc.prod_right_slice x)).coeFn_toLp

 theorem smoothCompactKernelRow_contDiff
    (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (K : Space n × Space n → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    ContDiff ℝ ∞ (smoothCompactKernelRow μ K hK hKc) := by
  let B : Compacts (Space n) := ⟨Prod.snd '' tsupport K,hKc.image continuous_snd⟩
  have hsupp : ∀ x y,y∉(B : Set (Space n)) → K (x,y)=0 := by
    intro x y hy
    by_contra hz
    exact hy ⟨(x,y),subset_tsupport K hz,rfl⟩
  exact WeightedCalderon.Parametric.contDiff_Lp_of_common_compact_support B K hK hsupp
    (smoothCompactKernelRow μ K hK hKc) (smoothCompactKernelRow_ae μ K hK hKc)

 def smoothCompactKernelReading
    (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (K : Space n × Space n → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (F : Lp ℝ 2 μ) (x : Space n) : ℝ := ⟪smoothCompactKernelRow μ K hK hKc x,F⟫_ℝ

 theorem smoothCompactKernelReading_contDiff
    (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (K : Space n × Space n → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (F : Lp ℝ 2 μ) : ContDiff ℝ ∞ (smoothCompactKernelReading μ K hK hKc F) := by
  have h := (innerSL ℝ F).contDiff.comp (smoothCompactKernelRow_contDiff μ K hK hKc)
  change ContDiff ℝ ∞ (fun x => ⟪F,smoothCompactKernelRow μ K hK hKc x⟫_ℝ) at h
  convert h using 1
  funext x
  exact real_inner_comm _ _

 theorem smoothCompactKernelReading_integral
    (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (K : Space n × Space n → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (F : Lp ℝ 2 μ) (x : Space n) :
    Integrable (fun y => K (x,y)*F y) μ ∧
      smoothCompactKernelReading μ K hK hKc F x=∫ y,K (x,y)*F y ∂μ := by
  have heq : (fun y => ⟪smoothCompactKernelRow μ K hK hKc x y,F y⟫_ℝ)=ᵐ[μ]
      fun y => K (x,y)*F y := by
    filter_upwards [smoothCompactKernelRow_ae μ K hK hKc x] with y hy
    rw [hy]
    simp only [RCLike.inner_apply,conj_trivial]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (smoothCompactKernelRow μ K hK hKc x) F).congr heq,?_⟩
  rw [smoothCompactKernelReading,L2.inner_def]
  exact integral_congr_ae heq

end WeightedCalderon.GreenSource
