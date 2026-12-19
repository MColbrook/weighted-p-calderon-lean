module
public import NativeCenteredParityRadial
public import RadialFrozenCoefficientComparison
import Mathlib.Tactic

/-! Frozen comparison for a TRUE reflected flux with arbitrary centre value.
The genuine parity-constant flux is constructed on the finite ball, subtracted,
and proved invisible to EVERY H10 test. Its actual centred representative has
the required radial bound, including points on the face. Consequently the
comparison error depends on the UPPER forcing oscillation, not its nonzero
centre value or a false global reflected Holder hypothesis.
PDEAtlas frozen comparison and Mathlib Hilbert calculus reused with attribution.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem native_reflected_constant_matches_flux_parity {m : ℕ} [Fact (0 < m+1)]
    (c : Fin (m+1) → ℝ) (i : Fin (m+1))
    (x : EuclideanSpace ℝ (Fin (m+1))) :
    nativeParityScalarReflection (decide (i = Fin.last m)) (fun _ => c i) x =
      nativeParityConstantField c i x := by
  rw [nativeParityScalarReflection_constant]
  by_cases hi : i = Fin.last m <;> simp [nativeParityConstantField,hi]

theorem exists_actual_reflected_forcing_frozen_comparison {m : ℕ}
    [Fact (0 < m+1)]
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0)
    {R : ℝ} (hR : 0 < R)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (ball P R))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (δA δF : ℝ) (hδA : 0 ≤ δA) (hδF : 0 ≤ δF)
    (hA : ∀ i j, ∀ x ∈ ball P R, ‖A i j x - A i j P‖ ≤ δA)
    (hrep : ∀ i j, (a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (ball P R)] A i j)
    {α : ℝ} (hα : 0 < α)
    (hell : ∀ ξ : Fin (m+1) → ℝ,
      α * ∑ i, ξ i * ξ i ≤ ∑ i, ∑ j, A i j P * ξ j * ξ i)
    (u : H1SpaceOn (m+1) (ball P R))
    (F : Fin (m+1) → DerivLp (m+1) 2 (ball P R))
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ∀ i, ∀ y ∈
      {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩ ball P R,
      ‖f i y - f i P‖ ≤ δF)
    (hF : ∀ i, (F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (ball P R)]
        nativeParityScalarReflection (decide (i = Fin.last m)) (f i))
    (hu : ∀ V : H10SpaceOn (m+1) (ball P R),
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) u V =
        ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∃ b : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (ball P R),
    ∃ w : H10SpaceOn (m+1) (ball P R),
      (∀ i j, (b i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (ball P R)] fun _ => A i j P) ∧
      IsInteriorWeakDivergenceSolution b 0 (u - (w : H1SpaceOn (m+1) (ball P R))) ∧
      α^2 * ∑ i, ‖derivCoordCLM i w‖^2 ≤
        2 * (m+1 : ℝ) * (volume (ball P R)).toReal * δF^2 +
          2 * (m+1 : ℝ)^2 * δA^2 *
            ∑ j, ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) u‖^2 := by
  letI := isFiniteMeasure_domainMeasure_of_isBounded (isBounded_ball (x := P) (r := R))
  let c : Fin (m+1) → ℝ := fun i => f i P
  let F0 := nativeCenteredReflectedFlux (ball P R) F c
  let f0 : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ := fun i x =>
    nativeParityScalarReflection (decide (i = Fin.last m)) (f i) x -
      nativeParityScalarReflection (decide (i = Fin.last m)) (fun _ => f i P) x
  have hF0 (i) : (F0 i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (ball P R)] f0 i := by
    have hh := nativeCenteredReflectedFlux_ae (ball P R) F
      (fun j => nativeParityScalarReflection (decide (j = Fin.last m)) (f j)) hF c i
    filter_upwards [hh] with x hx
    change F0 i x = _
    rw [hx]
    exact congrArg (fun t : ℝ => nativeParityScalarReflection
      (decide (i = Fin.last m)) (f i) x - t)
      (native_reflected_constant_matches_flux_parity c i x).symm
  have hz (i) : f0 i P = 0 :=
    nativeCenteredParityReflection_at_center (decide (i = Fin.last m)) (f i) P hP
  have hf0 (i) : ∀ x ∈ ball P R, ‖f0 i x - f0 i P‖ ≤ δF := by
    intro x hx
    rw [hz,sub_zero]
    have hh := nativeCenteredParityReflection_radial
      (decide (i = Fin.last m)) (f i) P hP R (⟨δF,hδF⟩ : ℝ≥0) 0
      (by
        intro y hy
        change ‖f i y - f i P‖ ≤ δF * dist y P ^ (0 : ℝ)
        simpa only [Real.rpow_zero,mul_one] using hf i y hy) x hx
    change ‖f0 i x‖ ≤ δF * dist x P ^ (0 : ℝ) at hh
    simpa only [Real.rpow_zero,mul_one] using hh
  have hu0 := native_divergence_equation_center_reflected_flux
    (ball P R) isOpen_ball.measurableSet a u F c hu
  simpa only [Nat.cast_add,Nat.cast_one] using
    exists_frozen_comparison_of_radial_flux (by omega) P hR a A δA δF
      hδA hδF hA hrep hα hell u F0 f0 hf0 hF0 hu0

end WeightedCalderon.CriticalRegularity
