module

public import HalfspaceNonsymmetricCaccioppoli
public import HalfspaceSupportedH1Sobolev

/-! Constitutive-scale cancellation in the actual no-trace normal energy.
The genuine arbitrary-H1 nonsymmetric cutoff equation supplies its energy
inequality. Actual ellipticity/entry/load budgets carry the SAME positive
constitutive scale; its square is cancelled by ordered-field arithmetic.
The resulting constants are independent of that scale. No symmetry,
normal trace, H10 tail, energy estimate or altered all-test equation is
assumed. This generic one-test lemma awaits the actual source active-band
specialization. Reuse attributed accepted nonsymmetric native energy and
the true no-trace halfspace Sobolev/reflection tools. Codex AI
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem halfspace_window_relative_H1_normal_caccioppoli {m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (α Λ σ C μ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) (hσ : 0 < σ)
    (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        (α*σ)*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i)
    (hAnorm : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ*σ)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1) (hηE : tsupport η.toFun ⊆ E)
    (hEq : nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))) =
      -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j)
        (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))⟫_ℝ))
    (K : ℝ) (hK : 0 ≤ K) (hD : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ K)
    (hF : ∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → k < wkpBaseCoordinateCLM U x → ‖F j x‖ ≤ C*σ*(μ+1)) :
    let T := halfspaceUpperTailState k hk U
    α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      (16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*K^2*
        (∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))+
      8*(m+1)*C^2*(μ+1)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x}) := by
  let T := halfspaceUpperTailState k hk U
  let I := ∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂domainMeasure (m+1) (HalfSpace.upper (m+1))
  let e := (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (E ∩ {x | k < wkpBaseCoordinateCLM U x})
  have he := halfspace_window_nonsymmetric_H1_vector_caccioppoli_of_test E hE hμE A F U k hk
    (α*σ) (Λ*σ) (mul_pos hα hσ) (mul_nonneg hΛ hσ.le) hEll hAnorm
    η hη hηE hEq K hK hD (fun _ => C*σ*(μ+1)) (fun _ => by positivity) hF
  have hmax : max (Λ*σ) (α*σ)=max Λ α*σ := by
    rcases le_total Λ α with h | h
    · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_right h hσ.le)]
    · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_right h hσ.le)]
  have hscaled : σ^2*(α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2)≤σ^2*
      ((16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*K^2*I+
        8*(m+1)*C^2*(μ+1)^2*e) := by
    convert! he using 1
    · ring
    · simp only [hmax,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
  exact le_of_mul_le_mul_left hscaled (sq_pos_of_pos hσ)

end WeightedCalderon.CriticalRegularity
