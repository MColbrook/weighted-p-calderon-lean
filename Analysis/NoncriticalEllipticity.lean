module

public import NoncriticalAutonomousEquation
public import UniformTensorBounds

/-! Actual ellipticity and bounded coefficients on every compact
noncritical C2 background range. Compactness supplies the positive weight
minimum, lower and upper gradient norms, and finite coefficient bound.
The regularized flux is used only where its actual derivative equals DJ.
No global ellipticity of the cutoff flux is assumed or asserted.
-/

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.NonlinearRegularity

open MeasureTheory Set PDE SobolevSpace
open scoped InnerProductSpace Gradient ENNReal NNReal

variable {n : ℕ}

theorem matrix_quadratic_eq_inner (L : E n →L[ℝ] E n) (ξ : Fin n → ℝ) :
    (∑ i, ∑ j, L (EuclideanSpace.single j (1 : ℝ)) i * ξ j * ξ i) =
      ⟪(WithLp.toLp 2 ξ : E n), L (WithLp.toLp 2 ξ)⟫_ℝ := by
  have hi : ⟪(WithLp.toLp 2 ξ : E n), L (WithLp.toLp 2 ξ)⟫_ℝ =
      ∑ i, L (WithLp.toLp 2 ξ) i * ξ i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [clm_apply_eq_matrix_sum L (WithLp.toLp 2 ξ) i, Finset.sum_mul]

theorem exists_regularizedState_compact_ellipticity
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (p : ℝ) (hp : 1 < p) (γ u : E n → ℝ)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγpos : ∀ x ∈ Ω, 0 < γ x)
    (hu : ContDiffOn ℝ 2 u Ω) (hne : ∀ x ∈ Ω, ∇ u x ≠ 0)
    (K : Set (E n)) (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) :
    ∃ (ε θ Λ : ℝ) (hε : 0 < ε), 0 < θ ∧ 0 ≤ Λ ∧
      (∀ x ∈ K, ε < ‖∇ u x‖) ∧
      (∀ x ∈ K, ∀ i j, ‖regularizedCoefficient p ε hε γ i j (noncriticalState u x)‖ ≤ Λ) ∧
      ∀ x ∈ K, ∀ ξ : Fin n → ℝ,
        θ * ∑ i, ξ i * ξ i ≤
          ∑ i, ∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) * ξ j * ξ i := by
  classical
  have hg : ContinuousOn (∇ u) K :=
    (gradient_contDiffOn_one_of_contDiffOn_two Ω hΩ u hu).continuousOn.mono hKΩ
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hKne hg.norm
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hKne hg.norm
  obtain ⟨y, hy, hγmin⟩ := hK.exists_isMinOn hKne hγ.continuous.continuousOn
  let ε : ℝ := ‖∇ u z‖ / 2
  let N : ℝ := ‖∇ u w‖ + 1
  let c : ℝ := γ y
  have hzpos : 0 < ‖∇ u z‖ := norm_pos_iff.mpr (hne z (hKΩ hz))
  have hε : 0 < ε := half_pos hzpos
  have hN : 0 < N := by dsimp [N]; linarith [norm_nonneg (∇ u w)]
  have hc : 0 < c := hγpos y (hKΩ hy)
  have hband (x : E n) (hx : x ∈ K) : ε < ‖∇ u x‖ := by
    have hb : ‖∇ u z‖ ≤ ‖∇ u x‖ := hmin hx
    dsimp [ε]
    linarith
  have hgradHi (x : E n) (hx : x ∈ K) : ‖∇ u x‖ ≤ N := by
    have hb : ‖∇ u x‖ ≤ ‖∇ u w‖ := hmax hx
    dsimp [N]
    linarith
  have hcont (i j : Fin n) : ContinuousOn
      (fun x => regularizedCoefficient p ε hε γ i j (noncriticalState u x)) K :=
    (regularizedCoefficient_contDiff p ε hε γ hγ i j).continuous.comp_continuousOn
      ((noncriticalState_contDiffOn_one Ω hΩ u hu).continuousOn.mono hKΩ)
  choose B hB using fun i j => hK.exists_bound_of_continuousOn (hcont i j)
  let Λ : ℝ := ∑ i : Fin n, ∑ j : Fin n, max (B i j) 0
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_right _ _))
  have hupper (x : E n) (hx : x ∈ K) (i j : Fin n) :
      ‖regularizedCoefficient p ε hε γ i j (noncriticalState u x)‖ ≤ Λ := by
    have hr : max (B i j) 0 ≤ ∑ t : Fin n, max (B i t) 0 :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
    have hs : (∑ t : Fin n, max (B i t) 0) ≤ Λ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_right _ _)) (Finset.mem_univ i)
    exact (hB i j x hx).trans ((le_max_left _ _).trans (hr.trans hs))
  let θ := uniformTensorLower p c ε N
  have hθ : 0 < θ := uniformTensorLower_pos p c ε N hp hc hε hN
  refine ⟨ε, θ, Λ, hε, hθ, hΛ, hband, hupper, ?_⟩
  intro x hx ξ
  let v : E n := WithLp.toLp 2 ξ
  have hγx : 0 ≤ γ x := (hγpos x (hKΩ hx)).le
  have hco := (uniformTensor_coefficient_bounds p c (γ x) ε N (γ x) hp hc hγx hε hN
    (∇ u x) (hγmin hx) le_rfl (hband x hx).le (hgradHi x hx)).1
  have hnorm : ‖v‖ ^ 2 = ∑ i, ξ i * ξ i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin n, ξ i ^ 2) = ∑ i, ξ i * ξ i
    simp only [pow_two]
  have hmatrix : (∑ i, ∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) * ξ j * ξ i) =
      ⟪v, fluxDerivative p (γ x) (∇ u x) v⟫_ℝ := by
    simp_rw [regularizedCoefficient_noncriticalState p ε hε γ u x (hband x hx)]
    exact matrix_quadratic_eq_inner _ ξ
  calc
    θ * ∑ i, ξ i * ξ i = θ * ‖v‖ ^ 2 := by rw [hnorm]
    _ ≤ (γ x * ‖∇ u x‖ ^ (p - 2) * min 1 (p - 1)) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hco (sq_nonneg _)
    _ ≤ ⟪v, fluxDerivative p (γ x) (∇ u x) v⟫_ℝ :=
      (fluxDerivative_bounds p (γ x) hγx (∇ u x) v (hne x (hKΩ hx))).1
    _ = _ := hmatrix.symm

end WeightedCalderon.NonlinearRegularity

end
