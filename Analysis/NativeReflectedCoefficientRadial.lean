module
public import NativeCenteredParityRadial
public import ActualOddLinearDivergenceReflection
import Mathlib.Tactic

/-! Genuine radial bounds for the actual signed coefficient reflection.
The odd entries require their actual mixed frozen normal coefficients to vanish.
Those are exactly the coefficients eliminated by the constructed native shear.
No pairwise Holder continuity across a plane of mixed-coefficient jumps is
asserted. Both AE coefficient representation and centre values are proved.
PDEAtlas halfspace/Lp reflection and Mathlib finite-index calculus reused.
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
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

private theorem reflectedCoefficient_lastIndex :
    PDE.Common.lastIndex (n := m+1) = Fin.last m := by
  apply Fin.ext
  simp [PDE.Common.lastIndex]

theorem nativeNormalParity_eq_decide_last (i : Fin (m+1)) :
    nativeNormalParity i = decide (i = Fin.last m) := by
  simp only [nativeNormalParity,reflectedCoefficient_lastIndex]

theorem nativeParityScalarReflection_compatible_center
    (b : Bool) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0)
    (hc : b = true ∨ f P = 0) :
    nativeParityScalarReflection b f P = f P := by
  have hPb : P ∈ HalfSpace.boundary (m+1) := by
    simpa only [HalfSpace.boundary,mem_ofPred_eq,reflectedCoefficient_lastIndex] using hP
  have hfix := HalfSpace.reflect_eq_self_of_mem_boundary (m+1) hPb
  cases b with
  | false =>
      have hz : f P = 0 := hc.resolve_left (by decide)
      simp [nativeParityScalarReflection,hfix,hz]
  | true => simp [nativeParityScalarReflection,hfix]

theorem nativeParityScalarReflection_radial_of_compatible_center
    (b : Bool) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0)
    (hc : b = true ∨ f P = 0) (rho : ℝ) (C a : ℝ≥0)
    (hf : ∀ y ∈
      {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩ ball P rho,
      ‖f y - f P‖ ≤ (C : ℝ) * dist y P ^ (a : ℝ)) :
    ∀ x ∈ ball P rho,
      ‖nativeParityScalarReflection b f x - nativeParityScalarReflection b f P‖ ≤
        (C : ℝ) * dist x P ^ (a : ℝ) := by
  have hbase (x : EuclideanSpace ℝ (Fin (m+1))) :
      nativeParityScalarReflection b (fun _ => f P) x = f P := by
    rw [nativeParityScalarReflection_constant]
    cases b with
    | false =>
        have hz : f P = 0 := hc.resolve_left (by decide)
        simp [hz,nativeOddNormalConstant]
    | true => simp
  have hcenter := nativeParityScalarReflection_compatible_center b f P hP hc
  simpa only [hbase,hcenter] using
    nativeCenteredParityReflection_radial b f P hP rho C a hf

def nativeReflectedCoefficientPoint
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (i j : Fin (m+1)) : EuclideanSpace ℝ (Fin (m+1)) → ℝ :=
  nativeParityScalarReflection
    (decide (i = Fin.last m) == decide (j = Fin.last m)) (A i j)

theorem nativeOddCoefficientReflection_ae_of_ae_eq
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ i j, (a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] A i j)
    (i j : Fin (m+1)) :
    (nativeOddCoefficientReflection a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[volume] nativeReflectedCoefficientPoint A i j := by
  simpa only [nativeOddCoefficientReflection,nativeReflectedCoefficientPoint,
    nativeNormalParity_eq_decide_last] using
      nativeParityScalarReflection_ae (nativeNormalParity i == nativeNormalParity j)
        (a i j) (A i j) (hA i j)

theorem native_frozen_cross_implies_reflected_parity_compatibility
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1)))
    (hcross : ∀ i : Fin m, A i.castSucc (Fin.last m) P = 0 ∧
      A (Fin.last m) i.castSucc P = 0)
    (i j : Fin (m+1)) :
    (decide (i = Fin.last m) == decide (j = Fin.last m)) = true ∨ A i j P = 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · left; simp
    · exact Or.inr (hcross l).2
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · exact Or.inr (hcross k).1
    · left; simp

theorem nativeReflectedCoefficientPoint_at_center
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0)
    (hcross : ∀ i : Fin m, A i.castSucc (Fin.last m) P = 0 ∧
      A (Fin.last m) i.castSucc P = 0)
    (i j : Fin (m+1)) :
    nativeReflectedCoefficientPoint A i j P = A i j P :=
  nativeParityScalarReflection_compatible_center _ _ P hP
    (native_frozen_cross_implies_reflected_parity_compatibility A P hcross i j)

theorem nativeReflectedCoefficientPoint_radial
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0)
    (hcross : ∀ i : Fin m, A i.castSucc (Fin.last m) P = 0 ∧
      A (Fin.last m) i.castSucc P = 0)
    (rho : ℝ) (C a : ℝ≥0)
    (hA : ∀ i j, ∀ y ∈
      {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩ ball P rho,
      ‖A i j y - A i j P‖ ≤ (C : ℝ) * dist y P ^ (a : ℝ))
    (i j : Fin (m+1)) :
    ∀ x ∈ ball P rho,
      ‖nativeReflectedCoefficientPoint A i j x -
        nativeReflectedCoefficientPoint A i j P‖ ≤
          (C : ℝ) * dist x P ^ (a : ℝ) :=
  nativeParityScalarReflection_radial_of_compatible_center _ _ P hP
    (native_frozen_cross_implies_reflected_parity_compatibility A P hcross i j)
    rho C a (hA i j)

end WeightedCalderon.CriticalRegularity
