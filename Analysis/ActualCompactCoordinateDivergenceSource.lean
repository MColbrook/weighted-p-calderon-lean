module
public import ActualContinuousWeakDerivativeCutoff
public import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace
import Mathlib.Tactic
/-! A genuine compact L2 divergence forcing from a continuous scalar source.
The literal primitive/cutoff derivative is derived and the equality holds
against EVERY native H10 test. No source derivative is assumed.
Mathlib Lp representative identities and PDEAtlas directional IBP reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_compact_coordinate_divergence_source
    (i : Fin (m+1)) (f : E→ℝ) (hf : Continuous f)
    (χ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ (⊤ : ℕ∞)) :
    ∃ F g : DerivLp (m+1) 2 (HalfSpace.upper (m+1)),
      (F : E→ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        (fun x => -(χ x*actualCoordinatePrimitive i f x)) ∧
      (g : E→ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        (fun x => χ x*f x+PDE.partialDeriv i χ.toFun x*actualCoordinatePrimitive i f x) ∧
      ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
        ⟪F,derivCoordCLM i V⟫_ℝ=⟪g,baseCoordCLM V⟫_ℝ := by
  let q (x : E) := χ x*actualCoordinatePrimitive i f x
  let g0 (x : E) := χ x*f x+PDE.partialDeriv i χ.toFun x*actualCoordinatePrimitive i f x
  have hP := actualCoordinatePrimitive_continuous i f hf
  have hDχ : Continuous (PDE.partialDeriv i χ.toFun) := by
    simpa only [PDE.iteratedPartialDeriv] using!
      (PDE.contDiff_top_iteratedPartialDeriv χ.contDiff [i]).continuous
  have hDχc : HasCompactSupport (PDE.partialDeriv i χ.toFun) := by
    simpa only [PDE.iteratedPartialDeriv] using! χ.hasCompactSupport.iteratedPartialDeriv [i]
  have hqc : HasCompactSupport q := HasCompactSupport.mul_right χ.hasCompactSupport
  have hgc : HasCompactSupport g0 :=
    (HasCompactSupport.mul_right χ.hasCompactSupport).add
      (HasCompactSupport.mul_right hDχc)
  have hqcont : Continuous q := χ.contDiff.continuous.mul hP
  have hgcont : Continuous g0 :=
    (χ.contDiff.continuous.mul hf).add (hDχ.mul hP)
  have hqMem : MemLp q 2 (domainMeasure (m+1) (HalfSpace.upper (m+1))) :=
    (hqcont.memLp_of_hasCompactSupport hqc (μ := volume)).mono_measure Measure.restrict_le_self
  have hgMem : MemLp g0 2 (domainMeasure (m+1) (HalfSpace.upper (m+1))) :=
    (hgcont.memLp_of_hasCompactSupport hgc (μ := volume)).mono_measure Measure.restrict_le_self
  let Q := hqMem.toLp q
  let G := hgMem.toLp g0
  have hQ := hqMem.coeFn_toLp
  have hG := hgMem.coeFn_toLp
  have hWeak := actual_continuous_weak_derivative_mul_compact i
    (actualCoordinatePrimitive i f) f hP hf (actualCoordinatePrimitive_hasWeakDerivative i f hf) χ
  have hNative : HasWeakDerivativeOn (HalfSpace.upper (m+1)) [i]
      (Q : E→ℝ) (G : E→ℝ) :=
    (hWeak.mono (HalfSpace.isOpen_upper (m+1)).measurableSet
      (subset_univ _)).congr_ae hQ.symm hG.symm
  refine ⟨-Q,G,?_,hG,?_⟩
  · filter_upwards [Lp.coeFn_neg Q,hQ] with x hn hqx
    exact hn.trans (congrArg Neg.neg hqx)
  · intro V
    have hh := weakDerivative_integrationByParts_H10 i Q G hNative V
    rw [inner_neg_left]
    linarith only [hh]

end WeightedCalderon.CriticalRegularity
