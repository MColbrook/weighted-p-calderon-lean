module
public import NativeCenteredReflectedFlux
public import NativeParityLpProduct
public import RadialReflectionHolderBound
import Mathlib.Tactic

/-! Actual parity reflection becomes radially small after subtracting its
parity-reflected centre value. The centre need not have vanishing flux.
Only centrewise bounds are asserted; odd cross-plane jumps are not declared
pairwise Holder continuous. The reflection and constant fields are explicit.
Reuses attributed PDEAtlas halfspace reflection and Mathlib Holder calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem nativeReflection_lastIndex {m : ℕ} [Fact (0 < m+1)] :
    PDE.Common.lastIndex (n := m+1) = Fin.last m := by
  apply Fin.ext
  simp [PDE.Common.lastIndex]

def nativeParityScalarReflection {m : ℕ} [Fact (0 < m+1)]
    (b : Bool) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m+1))) : ℝ :=
  if x ∈ HalfSpace.upper (m+1) then f x
  else if b then f (HalfSpace.reflect (m+1) x) else -f (HalfSpace.reflect (m+1) x)

theorem nativeParityScalarReflection_constant {m : ℕ} [Fact (0 < m+1)]
    (b : Bool) (c : ℝ) (x : EuclideanSpace ℝ (Fin (m+1))) :
    nativeParityScalarReflection b (fun _ => c) x =
      if b then c else nativeOddNormalConstant c x := by
  cases b <;> by_cases hx : 0 < x (Fin.last m) <;>
    simp [nativeParityScalarReflection,nativeOddNormalConstant,
      HalfSpace.upper,nativeReflection_lastIndex,hx]

theorem nativeParityScalarReflection_ae {m : ℕ} [Fact (0 < m+1)]
    {p : ENNReal} [Fact (1 ≤ p)] (b : Bool)
    (u : DerivLp (m+1) p (HalfSpace.upper (m+1)))
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) :
    (nativeParityExtend b u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[volume] nativeParityScalarReflection b f :=
  nativeParityExtend_piecewise_of_ae_eq b u f hf

theorem nativeCenteredParityReflection_at_center {m : ℕ} [Fact (0 < m+1)]
    (b : Bool) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0) :
    nativeParityScalarReflection b f P -
      nativeParityScalarReflection b (fun _ => f P) P = 0 := by
  have hPb : P ∈ HalfSpace.boundary (m+1) := by
    simpa only [HalfSpace.boundary,mem_ofPred_eq,nativeReflection_lastIndex] using hP
  have hfix := HalfSpace.reflect_eq_self_of_mem_boundary (m+1) hPb
  cases b <;> by_cases hu : P ∈ HalfSpace.upper (m+1) <;>
    simp [nativeParityScalarReflection,hu,hfix]

theorem nativeCenteredParityReflection_radial {m : ℕ} [Fact (0 < m+1)]
    (b : Bool) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0)
    (rho : ℝ) (C a : ℝ≥0)
    (hf : ∀ y ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩ ball P rho,
      ‖f y - f P‖ ≤ (C : ℝ) * dist y P ^ (a : ℝ)) :
    ∀ x ∈ ball P rho,
      ‖nativeParityScalarReflection b f x -
        nativeParityScalarReflection b (fun _ => f P) x‖ ≤
          (C : ℝ) * dist x P ^ (a : ℝ) := by
  intro x hx
  have hPb : P ∈ HalfSpace.boundary (m+1) := by
    simpa only [HalfSpace.boundary,mem_ofPred_eq,nativeReflection_lastIndex] using hP
  have hdist : dist (HalfSpace.reflect (m+1) x) P = dist x P := by
    rw [dist_comm,dist_eq_norm,
      HalfSpace.norm_sub_reflect_eq_of_mem_boundary (m+1) x hPb,
      ← dist_eq_norm,dist_comm]
  by_cases hu : x ∈ HalfSpace.upper (m+1)
  · have hxU : 0 < x (Fin.last m) := by
      simpa only [HalfSpace.upper,mem_ofPred_eq,nativeReflection_lastIndex] using hu
    simpa only [nativeParityScalarReflection,ite_eq_left hu] using hf x ⟨hxU.le,hx⟩
  · have hxU : x (Fin.last m) ≤ 0 := by
      have hn : ¬ 0 < x (Fin.last m) := by
        simpa only [HalfSpace.upper,mem_ofPred_eq,nativeReflection_lastIndex] using hu
      linarith
    have href : 0 ≤ HalfSpace.reflect (m+1) x (Fin.last m) := by
      simpa only [nativeReflection_lastIndex.symm,
        HalfSpace.reflect_apply_last] using neg_nonneg.mpr hxU
    have hball : HalfSpace.reflect (m+1) x ∈ ball P rho := by
      simpa only [mem_ball,hdist] using hx
    have hh := hf (HalfSpace.reflect (m+1) x) ⟨href,hball⟩
    rw [hdist] at hh
    cases b <;> simp only [nativeParityScalarReflection,ite_eq_right hu,
      Bool.false_eq_true,ite_false,ite_true]
    · have he : -f (HalfSpace.reflect (m+1) x) - -f P =
          -(f (HalfSpace.reflect (m+1) x) - f P) := by ring
      rw [he,norm_neg]
      exact hh
    · exact hh

theorem nativeCenteredParityReflection_radial_of_holder {m : ℕ} [Fact (0 < m+1)]
    (b : Bool) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0)
    (rho : ℝ) (hRho : 0 < rho) (C a : ℝ≥0)
    (hf : HolderOnWith C a f
      ({y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩ ball P rho)) :
    ∀ x ∈ ball P rho,
      ‖nativeParityScalarReflection b f x -
        nativeParityScalarReflection b (fun _ => f P) x‖ ≤
          (C : ℝ) * dist x P ^ (a : ℝ) := by
  apply nativeCenteredParityReflection_radial b f P hP rho C a
  intro y hy
  have hPc : P ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩ ball P rho :=
    ⟨by change 0 ≤ P (Fin.last m); rw [hP],mem_ball_self hRho⟩
  simpa only [dist_eq_norm] using hf.dist_le hy hPc

end WeightedCalderon.CriticalRegularity
