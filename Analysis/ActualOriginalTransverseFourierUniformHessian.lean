module
public import ActualOriginalTransverseFourierHessianEstimate
public import ActualOriginalTransverseFourierRealPairNorm
/-! Uniform literal original H_h non-first Hessian norm estimate, including
the actual REAL compact-test operator as the zero-imaginary subspace.
The proof uses the preceding actual Fourier/Plancherel estimates. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem actual_sqrt_energy_bound (S D N : ℝ)
    (hD : 0≤D) (hN : 0≤N) (hS : S≤D*N^2) :
    Real.sqrt S ≤ (D+1)*N := by
  have h1 : D≤(D+1)^2 := by nlinarith
  have hRoot : Real.sqrt D≤D+1 := by
    have h := Real.sqrt_le_sqrt h1
    simpa only [Real.sqrt_sq (show 0≤D+1 by linarith)] using h
  calc
    Real.sqrt S ≤ Real.sqrt (D*N^2) := Real.sqrt_le_sqrt hS
    _ = Real.sqrt D*N := by rw [Real.sqrt_mul hD,Real.sqrt_sq hN]
    _ ≤ (D+1)*N := mul_le_mul_of_nonneg_right hRoot hN

theorem exists_actual_uniform_original_partial_fourier_hessian_bound
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ s,κ≤k s) (hupper : ∀ s,|k s|≤C) :
    ∃ M : ℝ, 1≤M ∧ ∀ (m : ℕ)
      {Ω : TopologicalSpace.Opens (Space (2+m))}
      (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)),
      let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
      let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
      Real.sqrt (∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a,
        ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative i
          (actualComplexCoordinateTestDerivative j v))‖^2) ≤
        M*‖actualComplexTestToL2
          (actualComplexProductPositive h b (transverseIndices a b) k hk v)‖ := by
  let D : ℝ := (1+C/κ)^2+2*κ⁻¹+(κ⁻¹)^2
  have hD : 0≤D :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
      (inv_nonneg.mpr hκ.le))) (sq_nonneg _)
  refine ⟨D+1,by linarith,?_⟩
  intro m Ω h v
  apply actual_sqrt_energy_bound _ D _ hD (norm_nonneg _)
  exact actual_original_partial_fourier_full_nonfirst_hessian_squared_estimate
    m k hk κ C hκ hC hlower hupper h v

theorem actual_original_real_partial_fourier_full_hessian_squared_estimate
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ s,κ≤k s) (hupper : ∀ s,|k s|≤C)
    (h : ℝ) (v : SmoothTest Ω) :
    let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
    let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
    (∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a,
      ‖toL2 (h^2 • coordinateTestDerivative i (coordinateTestDerivative j v))‖^2) ≤
      ((1+C/κ)^2+2*κ⁻¹+(κ⁻¹)^2)*
        ‖toL2 (productPositive h b (transverseIndices a b) k hk v)‖^2 := by
  have hb := actual_original_partial_fourier_full_nonfirst_hessian_squared_estimate
    m k hk κ C hκ hC hlower hupper h (actualComplexTestOfRealPair v 0)
  dsimp only at hb ⊢
  simp only [actualComplexScaledSecond_real_pair_norm_sq,
    actualComplexProductPositive_real_pair_norm_sq] at hb
  simpa only [map_zero,smul_zero,norm_zero,pow_two,mul_zero,add_zero] using hb

theorem exists_actual_uniform_original_REAL_partial_fourier_hessian_bound
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ s,κ≤k s) (hupper : ∀ s,|k s|≤C) :
    ∃ M : ℝ, 1≤M ∧ ∀ (m : ℕ)
      {Ω : TopologicalSpace.Opens (Space (2+m))}
      (h : ℝ) (v : SmoothTest Ω),
      let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
      let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
      Real.sqrt (∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a,
        ‖toL2 (h^2 • coordinateTestDerivative i (coordinateTestDerivative j v))‖^2) ≤
        M*‖toL2 (productPositive h b (transverseIndices a b) k hk v)‖ := by
  let D : ℝ := (1+C/κ)^2+2*κ⁻¹+(κ⁻¹)^2
  have hD : 0≤D :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
      (inv_nonneg.mpr hκ.le))) (sq_nonneg _)
  refine ⟨D+1,by linarith,?_⟩
  intro m Ω h v
  apply actual_sqrt_energy_bound _ D _ hD (norm_nonneg _)
  exact actual_original_real_partial_fourier_full_hessian_squared_estimate
    m k hk κ C hκ hC hlower hupper h v

end WeightedCalderon.TransverseFourier
end
