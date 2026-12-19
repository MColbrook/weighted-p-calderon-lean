module

public import UniformFiniteSobolev
public import ActualBackgroundMultipliers
public import PulledFamilySobolevMultiplier
public import OuterWeightSobolevMultiplier
public import ExponentialWeightSobolevMultiplier

/-!
# Actual coefficient graphs for the nonlinear correction

Every field below is a genuine bounded Sobolev graph of the literal cutoff,
inverse coordinates, Jacobian or finite-ansatz background. A single positive
parameter interval works at all orders. At each order one common bound works
for every field and every small positive parameter. No coefficient norm,
derivative estimate or regularity certificate is an input.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev ContDiff

noncomputable section

structure FluxCoefficientGraphs (d k : ℕ) where
  J : Fin d → Fin d → WholeTop d (k + 1)
  q : Fin d → WholeTop d (k + 1)
  g : WholeTop d (k + 1)
  a : WholeTop d (k + 1)
  w : WholeTop d (k + 1)
  b : WholeTop d k

def FluxCoefficientGraphs.normBound {d k : ℕ}
    (B : FluxCoefficientGraphs d k) (D : ℝ) : Prop :=
  (∀ i j, ‖B.J i j‖ ≤ D) ∧ (∀ i, ‖B.q i‖ ≤ D) ∧
    ‖B.g‖ ≤ D ∧ ‖B.a‖ ≤ D ∧ ‖B.w‖ ≤ D ∧ ‖B.b‖ ≤ D

abbrev ActualCoefficientIndex (d : ℕ) :=
  (Fin d × Fin d) ⊕ (Fin d ⊕ (Fin 2 ⊕ Fin 2))

variable {n : ℕ}

def actualCoefficientFunction (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ)
    (c χ : Space (n + 2) → ℝ) (i : ActualCoefficientIndex (n + 2))
    (h : ℝ) (hh : 0 < h) (hs : |h| < C.radius) (Y : Space (n + 2)) : ℝ :=
  match i with
  | Sum.inl ij => χ (h • Y) *
      fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs (h • Y))
          (EuclideanSpace.basisFun (Fin (n + 2)) ℝ ij.2) ij.1
  | Sum.inr (Sum.inl j) => χ (h • Y) *
      actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hs (h • Y) j
  | Sum.inr (Sum.inr (Sum.inl j)) => χ (h • Y) *
      ‖actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hs
        (h • Y)‖ ^ (if j = 0 then (-2 : ℝ) else p - 2)
  | Sum.inr (Sum.inr (Sum.inr j)) =>
      if j = 0 then χ (h • Y) *
        (Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hs (h • Y))) /
          (fderiv ℝ (correctedFlatten n p hp h ell theta)
            (correctedFlattenInverse n p hp ell theta C h hh.ne' hs (h • Y))).det)
      else χ (h • Y) *
        (kappa p * Real.exp (c
          (correctedFlattenInverse n p hp ell theta C h hh.ne' hs (h • Y))))⁻¹

def ActualCoefficientRows (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ)
    (c χ : Space (n + 2) → ℝ) {k : ℕ}
    (h : ℝ) (hh : 0 < h) (hs : |h| < C.radius)
    (B : FluxCoefficientGraphs (n + 2) k) : Prop :=
  (∀ i j, HasWholeTopRows (B.J i j)
    (actualCoefficientFunction p hp ell theta C v M c χ (Sum.inl (i,j)) h hh hs)) ∧
  (∀ i, HasWholeTopRows (B.q i)
    (actualCoefficientFunction p hp ell theta C v M c χ (Sum.inr (Sum.inl i)) h hh hs)) ∧
  HasWholeTopRows B.g
    (actualCoefficientFunction p hp ell theta C v M c χ
      (Sum.inr (Sum.inr (Sum.inl 0))) h hh hs) ∧
  HasWholeTopRows B.a
    (actualCoefficientFunction p hp ell theta C v M c χ
      (Sum.inr (Sum.inr (Sum.inl 1))) h hh hs) ∧
  HasWholeTopRows B.w
    (actualCoefficientFunction p hp ell theta C v M c χ
      (Sum.inr (Sum.inr (Sum.inr 0))) h hh hs) ∧
  HasWholeTopRows B.b
    (actualCoefficientFunction p hp ell theta C v M c χ
      (Sum.inr (Sum.inr (Sum.inr 1))) h hh hs)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
theorem exists_actual_uniform_coefficient_graphs (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ∀ k : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε →
        ∀ hs : |h| < C.radius, ∃ B : FluxCoefficientGraphs (n + 2) k,
          ActualCoefficientRows p hp ell theta C v M c χ h hh hs B ∧ B.normBound D := by
  classical
  have hsingle (i : ActualCoefficientIndex (n + 2)) :
      ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ∀ k : ℕ,
        ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε →
          ∀ hs : |h| < C.radius, ∃ A : WholeTop (n + 2) k,
            HasWholeTopRows A
              (actualCoefficientFunction p hp ell theta C v M c χ i h hh hs) ∧ ‖A‖ ≤ D := by
    rcases i with ij | (j | (j | j))
    · simpa only [HasWholeTopRows, actualCoefficientFunction] using!
        exists_actual_Jacobian_entry_wholeTopSobolev p hp ell theta C ij.1 ij.2 χ hχ hχc
    · simpa only [HasWholeTopRows, actualCoefficientFunction] using!
        (exists_actual_backgroundGradient_component_multipliers p hp ell theta C v hv hvp M
          χ hχ hχc) |>.imp (fun ε hε => by
            rcases hε with ⟨he, heR, he1, hb⟩
            exact ⟨he, heR, he1, hb j⟩)
    · obtain ⟨ε, he, heR, he1, hb⟩ :=
        exists_actual_backgroundGradient_normPower_multipliers p hp ell theta C v hv hvp M
          χ hχ hχc
      refine ⟨ε, he, heR, he1, ?_⟩
      simpa only [HasWholeTopRows, actualCoefficientFunction] using!
        hb (if j = 0 then (-2 : ℝ) else p - 2)
    · by_cases hj : j = 0
      · simpa only [HasWholeTopRows, actualCoefficientFunction, hj, ↓reduceIte] using!
          exists_actual_outerWeight_wholeTopSobolev p hp ell theta C c hc χ hχ hχc
      · have hfun (h : ℝ) (hh : 0 < h) (hs : |h| < C.radius) :
            actualCoefficientFunction p hp ell theta C v M c χ
              (Sum.inr (Sum.inr (Sum.inr j))) h hh hs =
              (fun Y => χ (h • Y) *
                (kappa p * Real.exp (c
                  (correctedFlattenInverse n p hp ell theta C h hh.ne' hs (h • Y))))⁻¹) := by
            funext Y
            simp only [actualCoefficientFunction, hj, ↓reduceIte]
        simpa only [HasWholeTopRows, hfun] using!
          exists_actual_inverseNormalization_wholeTopSobolev p hp ell theta C c hc χ hχ hχc
  obtain ⟨ε, he, heR, he1, hfamily⟩ := exists_uniform_finite_wholeTop_family
    C.radius C.radius_pos (actualCoefficientFunction p hp ell theta C v M c χ) hsingle
  refine ⟨ε, he, heR, he1, fun k => ?_⟩
  obtain ⟨D1, hD1, hhigh⟩ := hfamily (k + 1)
  obtain ⟨D0, hD0, hlow⟩ := hfamily k
  refine ⟨D1 + D0, add_nonneg hD1 hD0, fun h hh hhε hs => ?_⟩
  obtain ⟨A1, hrows1, hnorm1⟩ := hhigh h hh hhε hs
  obtain ⟨A0, hrows0, hnorm0⟩ := hlow h hh hhε hs
  let B : FluxCoefficientGraphs (n + 2) k :=
    { J := fun i j => A1 (Sum.inl (i,j))
      q := fun i => A1 (Sum.inr (Sum.inl i))
      g := A1 (Sum.inr (Sum.inr (Sum.inl 0)))
      a := A1 (Sum.inr (Sum.inr (Sum.inl 1)))
      w := A1 (Sum.inr (Sum.inr (Sum.inr 0)))
      b := A0 (Sum.inr (Sum.inr (Sum.inr 1))) }
  have hb1 (i) : ‖A1 i‖ ≤ D1 + D0 := (hnorm1 i).trans (le_add_of_nonneg_right hD0)
  have hb0 (i) : ‖A0 i‖ ≤ D1 + D0 := (hnorm0 i).trans (le_add_of_nonneg_left hD1)
  refine ⟨B, ?_, ?_⟩
  · exact ⟨fun i j => hrows1 _, fun i => hrows1 _,
      hrows1 _, hrows1 _, hrows1 _, hrows0 _⟩
  · exact ⟨fun i j => hb1 _, fun i => hb1 _, hb1 _, hb1 _, hb1 _, hb0 _⟩


end

end WeightedCalderon.Nonlinear
