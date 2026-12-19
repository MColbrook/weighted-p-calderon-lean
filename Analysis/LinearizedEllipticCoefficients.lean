module

public import LinearizedLocalCoefficients

/-! Genuine L-infinity coefficient graphs for the actual Frechet
linearized tensor, with the original pointwise matrix representation
and a proved positive uniform ellipticity constant. No coefficient
realization or ellipticity conclusion is assumed. These are the exact
weak-form inputs of the PDEAtlas interior regularity theorem.
New bridge: Codex AI. -/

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

variable (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N)

 def coefficientLp (i j : Fin n) : SobolevSpace.GraphSpace.DerivLp n ∞ V :=
  (coefficient_memLp_top V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi i j).toLp
    (coefficient p γ a i j)

 theorem coefficientLp_ae (i j : Fin n) :
    (coefficientLp V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi i j : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n V] coefficient p γ a i j :=
  (coefficient_memLp_top V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi i j).coeFn_toLp

 theorem coefficientLp_elliptic (hp : 1 < p) :
    AEUniformlyElliptic (coefficientLp V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi)
      (uniformTensorLower p c δ N) := by
  refine ⟨uniformTensorLower_pos p c δ N hp hc hδ hN, ?_⟩
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure n V, ∀ i j : Fin n,
      coefficientLp V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi i j x =
        coefficient p γ a i j x := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact coefficientLp_ae V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi i j
  filter_upwards [hrows, ae_restrict_mem hV.measurableSet] with x hAx hxV
  intro ξ
  simp_rw [hAx]
  rw [coefficient_quadratic]
  let v : Space n := WithLp.toLp 2 ξ
  have hn : ‖v‖^2 = ∑ i, ξ i * ξ i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin n, ξ i ^ 2) = ∑ i, ξ i * ξ i
    simp only [pow_two]
  have hγx : 0 ≤ γ x := (lt_of_lt_of_le hc (hlo x hxV)).le
  have hnz : a x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hxV))
  have hcoef := (uniformTensor_coefficient_bounds p c C δ N (γ x)
    hp hc hC hδ hN (a x) (hlo x hxV) (hhi x hxV) (halo x hxV) (hahi x hxV)).1
  calc
    _ = uniformTensorLower p c δ N * ‖v‖^2 := by rw [hn]
    _ ≤ (γ x * ‖a x‖^(p-2) * min 1 (p-1)) * ‖v‖^2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ ≤ ⟪v,fluxDerivative p (γ x) (a x) v⟫_ℝ :=
      (fluxDerivative_bounds p (γ x) hγx (a x) v hnz).1

 theorem coefficient_symmetric (i j : Fin n) (x : Space n) :
    coefficient p γ a i j x = coefficient p γ a j i x := by
  have h := fluxDerivative_symmetric p (γ x) (a x)
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  simpa only [coefficient, EuclideanSpace.inner_single_left, map_one, one_mul] using! h

end WeightedCalderon.LinearizedLocal

end
