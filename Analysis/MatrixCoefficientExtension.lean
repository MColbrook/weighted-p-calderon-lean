module

public import DistributionalElliptic
public import PDE.Spaces.Sobolev.Approximation.Mollification.PositiveCoefficientExtension

/-!
# A genuine globally elliptic matrix extension from local smooth coefficients

The same compact smooth scalar cutoff is used for every matrix entry.
The extension is a convex interpolation with c times the identity, so the
full matrix quadratic lower bound is preserved. No positivity is imposed
on off-diagonal entries. The extension and all first derivatives are actual
bounded L∞ rows, yielding an actual W1-infinity matrix for the Friedrichs
argument. The proof makes no uniform-in-parameter norm assertion.

The compact scalar extension construction is adapted from PDEAtlas Team,
PositiveCoefficientExtension.lean, Apache-2.0, immutable pin
5667695a5658fd715b2b0066e961f33fe056b258. New matrix assembly and proofs:
Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Sobolev Topology
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

def extendedMatrixEntry (a : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (W : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (if i = j then c else 0) + ballCutoff a hR x * (W i j x - (if i = j then c else 0))

theorem extendedMatrixEntry_contDiff {m : ℕ∞}
    (a : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (W : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (hW : ∀ i j, ContDiffOn ℝ m (W i j) (ball a (3 * R))) (i j : Fin n) :
    ContDiff ℝ m (extendedMatrixEntry a hR W c i j) := by
  let χ := ballCutoff a hR
  have hχ : ContDiff ℝ m χ := χ.contDiff.of_le (by simp)
  have hinside {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tsupport χ.toFun) :
      x ∈ ball a (3 * R) :=
    closedBall_subset_ball (by linarith) (tsupport_ballCutoff_subset a hR hx)
  have hp : ContDiff ℝ m
      (fun x ↦ χ x * (W i j x - (if i = j then c else 0))) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ.toFun
    · exact hχ.contDiffAt.mul
        (((hW i j).contDiffAt (isOpen_ball.mem_nhds (hinside hx))).sub contDiffAt_const)
    · have hz : (fun y ↦ χ y * (W i j y - (if i = j then c else 0))) =ᶠ[𝓝 x]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport χ.toFun).isOpen_compl.mem_nhds hx] with y hy
        have hy0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        rw [hy0, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  exact contDiff_const.add hp

theorem extendedMatrixEntry_compact_perturbation
    (a : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (W : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (i j : Fin n) :
    HasCompactSupport (fun x ↦ extendedMatrixEntry a hR W c i j x - (if i = j then c else 0)) := by
  have hcompact : HasCompactSupport (fun x ↦ ballCutoff a hR x *
      (W i j x - (if i = j then c else 0))) :=
    (ballCutoff a hR).hasCompactSupport.mul_right
  simpa only [extendedMatrixEntry, add_sub_cancel_left] using hcompact

theorem extendedMatrixEntry_eqOn
    (a : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (W : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (i j : Fin n) :
    EqOn (extendedMatrixEntry a hR W c i j) (W i j) (closedBall a R) := by
  intro x hx
  simp only [extendedMatrixEntry, ballCutoff_eq_one a hR hx, one_mul, add_sub_cancel]

theorem affine_matrix_quadratic_identity (η c : ℝ) (W : Fin n → Fin n → ℝ) (ξ : Fin n → ℝ) :
    (∑ i, ∑ j, ((if i = j then c else 0) + η * (W i j - (if i = j then c else 0))) * ξ j * ξ i) =
      (1 - η) * c * (∑ i, (ξ i) ^ 2) + η * (∑ i, ∑ j, W i j * ξ j * ξ i) := by
  have hd : (∑ i, ∑ j, (if i = j then c else 0) * ξ j * ξ i) = c * ∑ i, (ξ i) ^ 2 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [pow_two, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ht (i j : Fin n) :
      ((if i = j then c else 0) + η * (W i j - (if i = j then c else 0))) * ξ j * ξ i =
        (if i = j then c else 0) * ξ j * ξ i +
          η * (W i j * ξ j * ξ i - (if i = j then c else 0) * ξ j * ξ i) := by ring
  calc
    _ = (∑ i, ∑ j, (if i = j then c else 0) * ξ j * ξ i) +
        η * ((∑ i, ∑ j, W i j * ξ j * ξ i) -
          ∑ i, ∑ j, (if i = j then c else 0) * ξ j * ξ i) := by
      simp_rw [ht]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
    _ = _ := by rw [hd]; ring

theorem extendedMatrixEntry_elliptic
    (a : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (W : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (hell : ∀ x ∈ ball a (3 * R), ∀ ξ : Fin n → ℝ,
      c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j, W i j x * ξ j * ξ i)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) :
    c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j, extendedMatrixEntry a hR W c i j x * ξ j * ξ i := by
  rw [show (∑ i, ∑ j, extendedMatrixEntry a hR W c i j x * ξ j * ξ i) =
      (1 - ballCutoff a hR x) * c * (∑ i, (ξ i) ^ 2) +
        ballCutoff a hR x * (∑ i, ∑ j, W i j x * ξ j * ξ i) from
    affine_matrix_quadratic_identity (ballCutoff a hR x) c (fun i j ↦ W i j x) ξ]
  by_cases hx : x ∈ tsupport (ballCutoff a hR).toFun
  · have hin : x ∈ ball a (3 * R) :=
      closedBall_subset_ball (by linarith) (tsupport_ballCutoff_subset a hR hx)
    have hb := mul_le_mul_of_nonneg_left (hell x hin ξ) (ballCutoff_mem_Icc a x hR).1
    nlinarith only [hb]
  · have hzero : ballCutoff a hR x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hzero]
    simp only [sub_zero, one_mul, zero_mul, add_zero, le_refl]

end WeightedCalderon.Friedrichs
