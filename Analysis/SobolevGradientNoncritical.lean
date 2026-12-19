module

public import SobolevClassicalRepresentative
public import RelativeGradientRescaling
public import NoncriticalPerturbation
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Uniform true-gradient control from constructed Sobolev representatives

The genuine C² representative and its pointwise first-jet estimate are
constructed by the checked Sobolev embedding. Uniform global Lipschitz
bounds of the actual corrected coordinates bound their true Fréchet
Jacobian. Consequently a fixed Sobolev ball controls the actual transformed
gradient at every small h and makes the original exponential wave noncritical.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff InnerProductSpace

variable {d n k : ℕ}

theorem relativeGradient_norm_le_of_coordinate_bounds (axis : Fin d)
    (u : Space d → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hu : ∀ x, ‖u x‖ ≤ D) (hdu : ∀ x i, ‖PDE.partialDeriv i u x‖ ≤ D) (x : Space d) :
    ‖relativeGradient axis 1 u x‖ ≤ 2 * (d : ℝ) * D := by
  have hcoord (i : Fin d) : |relativeGradient axis 1 u x i| ≤ 2 * D := by
    have hb : |coordinateDerivative i u x| ≤ D := by
      simpa only [Real.norm_eq_abs, PDE.partialDeriv, coordinateDerivative,
        EuclideanSpace.basisFun_apply] using hdu x i
    rw [relativeGradient_coordinate_eq]
    simp only [one_mul]
    by_cases hi : i = axis
    · rw [if_pos hi]
      exact (abs_add_le _ _).trans (by simpa only [Real.norm_eq_abs, two_mul] using add_le_add (hu x) hb)
    · rw [if_neg hi, zero_add]
      linarith
  calc
    _ ≤ ∑ i : Fin d, |relativeGradient axis 1 u x i| := EuclideanSpace.norm_le_sum_abs _
    _ ≤ ∑ _i : Fin d, 2 * D := Finset.sum_le_sum (fun i _ => hcoord i)
    _ = _ := by simp; ring

set_option maxHeartbeats 1000000 in
theorem exists_uniform_actual_C2_gradient_representatives
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (hk : ((n + 2 : ℕ) : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (hm : 3 + (n + 2) / 2 ≤ k + 2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ U : WholeHk (n + 2) (k + 2),
      ∃ u : Space (n + 2) → ℝ, ContDiff ℝ 2 u ∧
        u =ᵐ[volume] baseRepresentative U ∧
        (∀ i : Fin (n + 2), PDE.partialDeriv i u =ᵐ[volume]
          baseRepresentative (partialDerivCLM i U)) ∧
        ∀ h : ℝ, ∀ hh : 0 < h, ∀ hs : |h| < C.radius, ∀ y : Space (n + 2),
          ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)).adjoint
            (relativeGradient 0 h (amplitudeRescale h u) y)‖ ≤ B * ‖U‖ := by
  obtain ⟨A, hA, hrep⟩ := exists_uniform_C2_sobolev_representatives (k := k + 1) hk
    (by simpa only [Nat.add_assoc] using hm)
  obtain ⟨L, D, hLip⟩ := correctedFlatten_uniform_bilipschitz n p hp ell theta C
  let B : ℝ := ((L : ℝ) + 1) * (2 * ((n + 2 : ℕ) : ℝ) * A + 1)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hdim : 0 ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdimA : 0 ≤ 2 * ((n + 2 : ℕ) : ℝ) * A := by positivity
  have hB : 1 ≤ B := by dsimp only [B]; nlinarith [L.coe_nonneg]
  refine ⟨B, hB, fun U => ?_⟩
  obtain ⟨u, hu, hurep, hdu, hb⟩ := hrep U
  refine ⟨u, hu, hurep, hdu, fun h hh hs y => ?_⟩
  let J := fderiv ℝ (correctedFlatten n p hp h ell theta)
    (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)
  have hJ : ‖J‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ (hLip h hh.ne' hs).1
  have hZ : ‖relativeGradient 0 1 u (h⁻¹ • y)‖ ≤
      2 * ((n + 2 : ℕ) : ℝ) * (A * ‖U‖) :=
    relativeGradient_norm_le_of_coordinate_bounds 0 u (A * ‖U‖) (by positivity)
      (fun x => (hb x).1) (fun x i => (hb x).2 i) _
  rw [relativeGradient_amplitudeRescale h hh.ne' 0 u (hu.of_le (by norm_num)) y]
  change ‖J.adjoint (relativeGradient 0 1 u (h⁻¹ • y))‖ ≤ _
  calc
    _ ≤ ‖J.adjoint‖ * ‖relativeGradient 0 1 u (h⁻¹ • y)‖ := J.adjoint.le_opNorm _
    _ = ‖J‖ * ‖relativeGradient 0 1 u (h⁻¹ • y)‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (L : ℝ) * (2 * ((n + 2 : ℕ) : ℝ) * (A * ‖U‖)) :=
      mul_le_mul hJ hZ (norm_nonneg _) L.coe_nonneg
    _ ≤ B * ‖U‖ := by
      have hc : (L : ℝ) * (2 * ((n + 2 : ℕ) : ℝ) * A) ≤ B := by
        dsimp only [B]
        nlinarith [L.coe_nonneg]
      convert! mul_le_mul_of_nonneg_right hc (norm_nonneg U) using 1 <;> ring

set_option maxHeartbeats 1000000 in
theorem exists_actualSobolev_noncritical_representatives
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (K : Set (Space (n + 2))) (hK : IsCompact K)
    (hk : ((n + 2 : ℕ) : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (hm : 3 + (n + 2) / 2 ≤ k + 2) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ U : WholeHk (n + 2) (k + 2), ‖U‖ ≤ δ →
        ∃ u : Space (n + 2) → ℝ, ContDiff ℝ 2 u ∧
          u =ᵐ[volume] baseRepresentative U ∧
          ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius, ∀ y ∈ K,
            waveAmplitude h 0 y / 8 <
              ‖gradient (actualComposedRelativeWave p hp ell theta h
                (fun z => actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs z +
                  amplitudeRescale h u z))
                (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖ := by
  obtain ⟨B, hB, hrep⟩ := exists_uniform_actual_C2_gradient_representatives p hp ell theta C hk hm
  obtain ⟨ε, he, heR, he1, hnoncritical⟩ :=
    exists_actual_noncritical_C1_perturbation_radius p hp ell theta C v hv hvp M K hK
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let δ : ℝ := 1 / (8 * B)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith
  refine ⟨ε, δ, he, heR, he1, hδ, hδ1, fun U hU => ?_⟩
  obtain ⟨u, hu, hurep, hdu, hgradient⟩ := hrep U
  refine ⟨u, hu, hurep, fun h hh hhε hs y hy => ?_⟩
  apply hnoncritical h hh hhε hs (amplitudeRescale h u)
    (amplitudeRescale_contDiff h u (hu.of_le (by norm_num))) ?_ y hy
  intro z hz
  have hb := (hgradient h hh hs z).trans (mul_le_mul_of_nonneg_left hU hB0.le)
  have hcancel : B * δ = (1 / 8 : ℝ) := by dsimp only [δ]; field_simp
  exact hb.trans_eq hcancel


end WeightedCalderon.Nonlinear
