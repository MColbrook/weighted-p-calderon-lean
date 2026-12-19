module
public import ActualScalarNormalImplicit
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
/-! A true smooth inverse in the scalar normal gradient coordinate. Position,
the full gradient-parameter vector and normal flux value are independent
parameters. The vertical derivative is calculated from the actual flux
derivative; invertibility is not a premise. The finite-order boundary bootstrap
can compose this ONE ambient smooth map with relatively regular parameters.
Attributed Mathlib/Winston Yin scalar IFT and standard real chain rule reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

def actualNormalReplacement (normal : Fin n) (z : X) (t : ℝ) : X :=
  z + (t-z normal) • EuclideanSpace.single normal 1

theorem exists_actual_smooth_normal_coordinate_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (normal : Fin n) (F : E × X → ℝ) (y0 : E) (z0 : X)
    (hF : ContDiffAt ℝ ∞ F (y0,z0))
    (hNormal : fderiv ℝ F (y0,z0) (0,EuclideanSpace.single normal 1) ≠ 0) :
    ∃ ψ : ((E × X) × ℝ) → ℝ,
      ψ ((y0,z0),F (y0,z0))=z0 normal ∧
      ContDiffAt ℝ ∞ ψ ((y0,z0),F (y0,z0)) ∧
      (∀ᶠ p in 𝓝 ((y0,z0),F (y0,z0)),
        F (p.1.1,actualNormalReplacement normal p.1.2 (ψ p))=p.2) ∧
      ∀ᶠ q in 𝓝 (((y0,z0),F (y0,z0)),z0 normal),
        F (q.1.1.1,actualNormalReplacement normal q.1.1.2 q.2)=q.1.2
          ↔ ψ q.1=q.2 := by
  let p0 : (E × X) × ℝ := ((y0,z0),F (y0,z0))
  let t0 : ℝ := z0 normal
  let A : (((E × X) × ℝ) × ℝ) → E × X :=
    fun q => (q.1.1.1,actualNormalReplacement normal q.1.1.2 q.2)
  let f : (((E × X) × ℝ) × ℝ) → ℝ := fun q => F (A q)-q.1.2
  have hA : ContDiff ℝ ∞ A := by
    dsimp [A,actualNormalReplacement]
    fun_prop
  have hA0 : A (p0,t0)=(y0,z0) := by
    simp [A,p0,t0,actualNormalReplacement]
  have hf : ContDiffAt ℝ ∞ f (p0,t0) := by
    have hF0 : ContDiffAt ℝ ∞ F (A (p0,t0)) := by
      rw [hA0]
      exact hF
    have hFA : ContDiffAt ℝ ∞ (fun q => F (A q)) (p0,t0) :=
      hF0.comp (p0,t0) hA.contDiffAt
    exact hFA.sub (by fun_prop)
  have hPt : HasDerivAt (fun t : ℝ => (p0,t))
      ((0 : (E × X) × ℝ),1) t0 :=
    (hasDerivAt_const t0 p0).prodMk (hasDerivAt_id t0)
  have hft := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t0 hPt
  have hPath : HasDerivAt
      (fun t : ℝ => (y0,z0+(t-t0) • EuclideanSpace.single normal 1))
      (0,EuclideanSpace.single normal 1) t0 := by
    simpa using (hasDerivAt_const t0 y0).prodMk
      ((hasDerivAt_const t0 z0).add
        (((hasDerivAt_id t0).sub_const t0).smul_const
          (EuclideanSpace.single normal 1)))
  have hFluxPath : HasDerivAt
      (fun t : ℝ => F (y0,z0+(t-t0) • EuclideanSpace.single normal 1)-F (y0,z0))
      (fderiv ℝ F (y0,z0) (0,EuclideanSpace.single normal 1)) t0 := by
    exact ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      t0 hPath (by simp)).sub_const _
  have hCalculated : fderiv ℝ f (p0,t0) (0,1)=
      fderiv ℝ F (y0,z0) (0,EuclideanSpace.single normal 1) := by
    apply hft.unique
    simpa only [Function.comp_def,f,A,p0,t0,actualNormalReplacement] using! hFluxPath
  have hN : fderiv ℝ f (p0,t0) (0,1) ≠ 0 := by
    rw [hCalculated]
    exact hNormal
  obtain ⟨ψ,hψ,hψSmooth,hEquation,hUnique⟩ :=
    exists_actual_scalar_implicit_of_nonzero_normal_derivative f (p0,t0)
      hf (by simp) hN
  have hZero : f (p0,t0)=0 := by
    simp [f,hA0,p0]
  refine ⟨ψ,hψ,hψSmooth,?_,?_⟩
  · filter_upwards [hEquation] with p hp
    have hp' : F (p.1.1,actualNormalReplacement normal p.1.2 (ψ p))-p.2=0 := by
      simpa only [f,A,hZero] using hp
    exact sub_eq_zero.mp hp'
  · filter_upwards [hUnique] with q hq
    simpa only [f,A,hZero,sub_eq_zero] using hq

end WeightedCalderon.CriticalRegularity
