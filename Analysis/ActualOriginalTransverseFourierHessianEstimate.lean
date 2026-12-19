module
public import ActualOriginalCoordinateSliceEnergyTransfer
public import ActualOriginalTransverseFourierScaledSlices
public import ActualOriginalTransverseFourier
public import ActualTransverseFourierHessianEnergy
public import ActualOriginalNonfirstHessianEnergyDecomposition
/-! Literal original H_h estimates by the actual transverse angular Fourier
transform, complex fibers, Plancherel, and original-coordinate Fubini.
Both mixed derivative orders and every transverse second derivative are kept.
Constants depend only on the two coefficient bounds. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set
open scoped ContDiff
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_original_partial_fourier_bb_estimate
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ s,κ≤k s) (hupper : ∀ s,|k s|≤C)
    (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
    let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
    ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative b
        (actualComplexCoordinateTestDerivative b v))‖^2 ≤
      (1+C/κ)^2*‖actualComplexTestToL2
        (actualComplexProductPositive h b (transverseIndices a b) k hk v)‖^2 := by
  dsimp only
  have hs := actual_original_slice_sum_squared_estimate m (σ := Fin 1)
    (fun _ => h^2 • actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2))
      (actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2)) v))
    (actualComplexProductPositive h (Fin.castAdd m (1 : Fin 2))
      (transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2))) k hk v)
    ((1+C/κ)^2) (fun a => by
      have hb := actual_partial_fourier_bb_energy h
        (fun p : Space 1 => k (p 0/h))
        (actual_fast_fiber_coefficient_contDiff h k hk) κ C hκ hC
        (fun p => hlower (p 0/h)) (fun p => hupper (p 0/h))
        (actualProductCoordinateSlice m v a)
        (actualProductCoordinateSlice_contDiff m v v.contDiff a)
        (actualProductCoordinateSlice_hasCompactSupport m v v.hasCompactSupport a)
      dsimp only at hb
      rw [actual_original_bb_scaled_slice,
        actual_original_productPositive_coordinate_slice m h k hk v a] at hb
      simpa only [Fin.sum_univ_one,actualProductCoordinateSlice,smul_apply,Pi.smul_apply] using hb)
  simpa only [Fin.sum_univ_one] using hs

theorem actual_original_partial_fourier_tt_estimate
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ s,κ≤k s) (hupper : ∀ s,|k s|≤C)
    (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
    let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
    (∑ ij : Fin m × Fin m,
      ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative (Fin.natAdd 2 ij.1)
        (actualComplexCoordinateTestDerivative (Fin.natAdd 2 ij.2) v))‖^2) ≤
      (κ⁻¹)^2*‖actualComplexTestToL2
        (actualComplexProductPositive h b (transverseIndices a b) k hk v)‖^2 := by
  dsimp only
  apply actual_original_slice_sum_squared_estimate m
    (fun ij : Fin m × Fin m => h^2 •
      actualComplexCoordinateTestDerivative (Fin.natAdd 2 ij.1)
        (actualComplexCoordinateTestDerivative (Fin.natAdd 2 ij.2) v))
    (actualComplexProductPositive h (Fin.castAdd m (1 : Fin 2))
      (transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2))) k hk v)
    ((κ⁻¹)^2)
  intro a
  have hb := actual_partial_fourier_tt_energy h
    (fun p : Space 1 => k (p 0/h))
    (actual_fast_fiber_coefficient_contDiff h k hk) κ C hκ hC
    (fun p => hlower (p 0/h)) (fun p => hupper (p 0/h))
    (actualProductCoordinateSlice m v a)
    (actualProductCoordinateSlice_contDiff m v v.contDiff a)
    (actualProductCoordinateSlice_hasCompactSupport m v v.hasCompactSupport a)
  simp only [actual_original_tt_scaled_slice,
    actual_original_productPositive_coordinate_slice m h k hk v a] at hb
  exact hb

theorem actual_original_partial_fourier_bt_estimate
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ s,κ≤k s) (hupper : ∀ s,|k s|≤C)
    (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
    let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
    (∑ i : Fin m, ‖actualComplexTestToL2 (h^2 •
      actualComplexCoordinateTestDerivative (Fin.natAdd 2 i)
        (actualComplexCoordinateTestDerivative b v))‖^2) ≤
      κ⁻¹*‖actualComplexTestToL2
        (actualComplexProductPositive h b (transverseIndices a b) k hk v)‖^2 := by
  dsimp only
  apply actual_original_slice_sum_squared_estimate m
    (fun i : Fin m => h^2 • actualComplexCoordinateTestDerivative (Fin.natAdd 2 i)
      (actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2)) v))
    (actualComplexProductPositive h (Fin.castAdd m (1 : Fin 2))
      (transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2))) k hk v)
    (κ⁻¹)
  intro a
  have hb := actual_partial_fourier_bt_energy h
    (fun p : Space 1 => k (p 0/h))
    (actual_fast_fiber_coefficient_contDiff h k hk) κ C hκ hC
    (fun p => hlower (p 0/h)) (fun p => hupper (p 0/h))
    (actualProductCoordinateSlice m v a)
    (actualProductCoordinateSlice_contDiff m v v.contDiff a)
    (actualProductCoordinateSlice_hasCompactSupport m v v.hasCompactSupport a)
  dsimp only at hb
  simp only [actual_original_bt_scaled_slice,
    actual_original_productPositive_coordinate_slice m h k hk v a] at hb
  exact hb

theorem actual_original_partial_fourier_full_nonfirst_hessian_squared_estimate
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ s,κ≤k s) (hupper : ∀ s,|k s|≤C)
    (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
    let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
    (∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a,
      ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative i
        (actualComplexCoordinateTestDerivative j v))‖^2) ≤
      ((1+C/κ)^2+2*κ⁻¹+(κ⁻¹)^2)*‖actualComplexTestToL2
        (actualComplexProductPositive h b (transverseIndices a b) k hk v)‖^2 := by
  have hBB := actual_original_partial_fourier_bb_estimate m k hk κ C hκ hC hlower hupper h v
  have hBT := actual_original_partial_fourier_bt_estimate m k hk κ C hκ hC hlower hupper h v
  have hTT := actual_original_partial_fourier_tt_estimate m k hk κ C hκ hC hlower hupper h v
  dsimp only at hBB hBT hTT ⊢
  rw [actual_original_nonfirst_hessian_energy_decomposition]
  nlinarith only [hBB,hBT,hTT]

end WeightedCalderon.TransverseFourier
end
