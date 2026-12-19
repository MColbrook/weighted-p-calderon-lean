module

public import NoncriticalTensorSmoothness
public import FluxDifferenceBounds
public import PDE.Elliptic.Variational.DivergenceForm

/-! Actual scalar matrix coefficients of the Frechet derivative tensor
on a smooth regular observation set. Smoothness, bounded L-infinity
realizations and ellipticity are derived from the genuine tensor and
explicit coefficient/gradient bands. No matrix/PDE identification is a
field. This supplies actual inputs for linear interior regularity.
New bridge: Codex AI; earlier derivative/matrix-coordinate
proofs and Mathlib Lp realizations are reused with attribution in imports. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 def coefficient (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (i j : Fin n) (x : Space n) : ℝ :=
  fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i

 theorem coefficient_contDiffOn (V : Set (Space n)) (hV : IsOpen V)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hne : ∀ x ∈ V, a x ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coefficient p γ a i j) V := by
  have hDJ := NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical V hV p γ a hγ ha hne
  have hvec := hDJ.clm_apply (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun _ : Space n => EuclideanSpace.single j (1 : ℝ)) V)
  exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn hvec

 def coefficientCap (p C δ N : ℝ) : ℝ :=
  C * (1 + |p - 2|) * max (δ ^ (p - 2)) (N ^ (p - 2))

 theorem coefficientCap_nonneg (p C δ N : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N) :
    0 ≤ coefficientCap p C δ N := by
  exact mul_nonneg (mul_nonneg hC (by positivity))
    (le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _))

 theorem coefficient_norm_le (p c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hN : 0 < N) (γ : Space n → ℝ) (a : Space n → Space n)
    (x : Space n) (hγlo : c ≤ γ x) (hγhi : γ x ≤ C)
    (halo : δ ≤ ‖a x‖) (hahi : ‖a x‖ ≤ N) (i j : Fin n) :
    ‖coefficient p γ a i j x‖ ≤ coefficientCap p C δ N := by
  have hγx : 0 ≤ γ x := (lt_of_lt_of_le hc hγlo).le
  have hnz : a x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ halo)
  have hp := (rpow_between_min_max p δ N hδ hN (a x) halo hahi).2
  have hcq : 0 ≤ 1 + |p-2| := by positivity
  calc
    _ ≤ ‖fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ))‖ :=
      PiLp.norm_apply_le _ i
    _ ≤ γ x * (1 + |p-2|) * ‖a x‖^(p-2) := by
      simpa only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] using
        fluxDerivative_norm_le p (γ x) hγx (a x) (EuclideanSpace.single j (1 : ℝ)) hnz
    _ ≤ coefficientCap p C δ N := mul_le_mul
      (mul_le_mul_of_nonneg_right hγhi hcq) hp
      (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hC hcq)

 theorem coefficient_quadratic (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (x : Space n) (ξ : Fin n → ℝ) :
    (∑ i, ∑ j, coefficient p γ a i j x * ξ j * ξ i) =
      ⟪(WithLp.toLp 2 ξ : Space n), fluxDerivative p (γ x) (a x) (WithLp.toLp 2 ξ)⟫_ℝ :=
  NonlinearRegularity.matrix_quadratic_eq_inner _ ξ

 theorem coefficient_aestronglyMeasurable (V : Set (Space n)) (hV : IsOpen V)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hne : ∀ x ∈ V, a x ≠ 0) (i j : Fin n) :
    AEStronglyMeasurable (coefficient p γ a i j) (SobolevSpace.domainMeasure n V) := by
  classical
  have hc := (coefficient_contDiffOn V hV p γ a hγ ha hne i j).continuousOn
  have hm : Measurable (V.piecewise (coefficient p γ a i j) (fun _ => 0)) :=
    hc.measurable_piecewise continuousOn_const hV.measurableSet
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
  simp [hx]

 theorem coefficient_memLp_top (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N) (i j : Fin n) :
    MemLp (coefficient p γ a i j) ∞ (SobolevSpace.domainMeasure n V) := by
  have hnz (x) (hx : x ∈ V) : a x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))
  apply memLp_top_of_bound (coefficient_aestronglyMeasurable V hV p γ a hγ ha hnz i j)
    (coefficientCap p C δ N)
  filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
  exact coefficient_norm_le p c C δ N hc hC hδ hN γ a x (hlo x hx) (hhi x hx) (halo x hx) (hahi x hx) i j

end WeightedCalderon.LinearizedLocal

end
