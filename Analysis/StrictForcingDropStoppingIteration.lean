module
public import GeometricVectorPowerRange

/-! Genuine finite stopping iteration with forcing retained. A sufficiently
small initial radius excludes the forcing branch at EVERY later radius,
because the chosen amplitude contraction is slower than the actual radius
contraction. The same actual component functions are used at all scales.
The Good predicate is a universally quantified later range property, not an
axiom or a claimed analytic estimate. Source PDE composition proves that property.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem exists_strict_forcing_drop_stopping_iteration
    (k : ℝ) (hk : 0 < k) (hk1 : k < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ k < θ ∧ (1/8 : ℝ) ≤ θ ∧
      ∀ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
      {n : ℕ} (v : Fin n → X → ℝ) (z : X) (Good : ℝ → ℝ → Prop)
      (B F R M : ℝ), 0 < M → M ≤ B → 0 ≤ F → 0 < R → F*R < M →
      (∀ i, ∀ᵐ x ∂μ, x ∈ ball z (4*R) → |v i x| ≤ M) →
      (∀ amp r : ℝ, 0 < amp → amp ≤ B → 0 < r → r ≤ R →
        (∀ i, ∀ᵐ x ∂μ, x ∈ ball z (4*r) → |v i x| ≤ amp) →
        amp ≤ F*r ∨
        (∀ i, ∀ᵐ x ∂μ, x ∈ ball z (r/2) → |v i x| ≤ k*amp) ∨ Good amp r) →
      ∀ j : ℕ,
        (∀ i, ∀ᵐ x ∂μ, x ∈ ball z (4*((1/8 : ℝ)^j*R)) →
          |v i x| ≤ θ^j*M) ∨
        ∃ i ≤ j, Good (θ^i*M) ((1/8 : ℝ)^i*R) := by
  let θ : ℝ := (k+1)/2
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have hkθ : k < θ := by dsimp only [θ]; linarith
  have hδθ : (1/8 : ℝ) ≤ θ := by dsimp only [θ]; linarith
  refine ⟨θ,hθ,hθ1,hkθ,hδθ,?_⟩
  intro X _ _ μ n v z Good B F R M hM hMB hF hR hFR hInitial hAlternative j
  induction j with
  | zero =>
    left
    simpa only [pow_zero,one_mul] using hInitial
  | succ j ih =>
    rcases ih with hCap | ⟨i,hij,hGood⟩
    · have hAmp : 0 < θ^j*M := mul_pos (pow_pos hθ _) hM
      have hAmpB : θ^j*M ≤ B :=
        (mul_le_of_le_one_left hM.le (pow_le_one₀ hθ.le hθ1.le)).trans hMB
      have hRad : 0 < (1/8 : ℝ)^j*R := mul_pos (pow_pos (by norm_num) _) hR
      have hRadR : (1/8 : ℝ)^j*R ≤ R :=
        mul_le_of_le_one_left hR.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hNoForce : F*((1/8 : ℝ)^j*R) < θ^j*M := by
        calc
          _ = (1/8 : ℝ)^j*(F*R) := by ring
          _ < (1/8 : ℝ)^j*M := mul_lt_mul_of_pos_left hFR (pow_pos (by norm_num) _)
          _ ≤ θ^j*M := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) hδθ j) hM.le
      rcases hAlternative (θ^j*M) ((1/8 : ℝ)^j*R)
        hAmp hAmpB hRad hRadR hCap with hForce | hDrop | hGood
      · exact False.elim (not_le_of_gt hNoForce hForce)
      · left
        intro i
        filter_upwards [hDrop i] with x hx he
        have hRadius : 4*((1/8 : ℝ)^(j+1)*R) = ((1/8 : ℝ)^j*R)/2 := by
          rw [pow_succ]
          ring
        have hBound : |v i x| ≤ k*(θ^j*M) := hx (by simpa only [hRadius] using he)
        have hAmpStep : k*(θ^j*M) ≤ θ^(j+1)*M := by
          calc
            _ ≤ θ*(θ^j*M) := mul_le_mul_of_nonneg_right hkθ.le hAmp.le
            _ = _ := by rw [pow_succ]; ring
        exact hBound.trans hAmpStep
      · exact Or.inr ⟨j,Nat.le_succ _,hGood⟩
    · exact Or.inr ⟨i,hij.trans (Nat.le_succ _),hGood⟩

end WeightedCalderon.CriticalRegularity
