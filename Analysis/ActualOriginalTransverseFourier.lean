module
public import ActualTransverseFourierOriginalOperator
public import ActualTransverseFourierFiberEstimates
public import ActualComplexFiberComplexEnergy
/-! The ACTUAL transverse angular Fourier transform of each original compact
test, its literal H_h conjugation and full complex one-dimensional energies.
The untouched y1, zero frequency and all h are retained. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actualOriginalTransverseFourierTest
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (ξ : Space m) :
    TestFunction (⊤ : TopologicalSpace.Opens (Space 1)) ℂ (⊤ : ℕ∞) :=
  actualTransverseFourierFiberTest (actualProductCoordinateSlice m v a)
    (actualProductCoordinateSlice_contDiff m v v.contDiff a)
    (actualProductCoordinateSlice_hasCompactSupport m v v.hasCompactSupport a) ξ

theorem actualOriginalTransverseFourierTest_apply
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a p : Space 1) (ξ : Space m) :
    actualOriginalTransverseFourierTest m v a ξ p =
      ∫ z : Space m, Complex.exp (Complex.ofReal (-inner ℝ z ξ)*Complex.I)*
        v ((actualProductCoordinateSplit m).symm ((a,p),z)) := by
  unfold actualOriginalTransverseFourierTest
  rw [actualTransverseFourierFiberTest_apply]
  exact actualAngularFourier_eq_integral _ ξ

theorem actual_fast_fiber_coefficient_contDiff
    (h : ℝ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun p : Space 1 => k (p 0/h)) := by
  have hread := fastCoefficient_contDiff k hk h (0 : Fin 1)
  have heq : fastCoefficient k h (0 : Fin 1) = (fun p : Space 1 => k (p 0/h)) := by
    funext p
    simp only [fastCoefficient,scaledCoordinate_apply]
  rw [heq] at hread
  exact hread

theorem actualOriginalTransverseFourierTest_product_intertwining
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (ξ : Space m) :
    actualOriginalTransverseFourierTest m
      (actualComplexProductPositive h (Fin.castAdd m (1 : Fin 2))
        (transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2))) k hk v) a ξ =
      actualComplexOneDimensionalFourierFiber h (h^2*‖ξ‖^2)
        (fun p : Space 1 => k (p 0/h)) (actual_fast_fiber_coefficient_contDiff h k hk)
        (actualOriginalTransverseFourierTest m v a ξ) := by
  ext p
  simp only [actualOriginalTransverseFourierTest,actualTransverseFourierFiberTest_apply]
  rw [←actual_original_productPositive_coordinate_slice m h k hk v a]
  exact actualPartialAngularFourier_product_intertwining h _
    (actual_fast_fiber_coefficient_contDiff h k hk) _
    (actualProductCoordinateSlice_contDiff m v v.contDiff a)
    (actualProductCoordinateSlice_hasCompactSupport m v v.hasCompactSupport a) ξ p

theorem actualOriginalTransverseFourierTest_complex_energy
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (ξ : Space m) :
    let w := actualOriginalTransverseFourierTest m v a ξ
    let F := actualOriginalTransverseFourierTest m
      (actualComplexProductPositive h (Fin.castAdd m (1 : Fin 2))
        (transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2))) k hk v) a ξ
    inner ℂ (actualComplexTestToL2 F) (actualComplexTestToL2 w) =
      ((h^2*‖actualComplexTestToL2 (actualComplexCoordinateTestDerivative 0 w)‖^2+
        (h^2*‖ξ‖^2)*(∫ p : Space 1, k (p 0/h)*‖w p‖^2) : ℝ) : ℂ) := by
  dsimp only
  rw [actualOriginalTransverseFourierTest_product_intertwining]
  exact actualComplexOneDimensionalFourierFiber_complex_energy h (h^2*‖ξ‖^2) _
    (actual_fast_fiber_coefficient_contDiff h k hk) _

theorem actualOriginalTransverseFourierTest_self_inner_im
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (ξ : Space m) :
    (inner ℂ (actualComplexTestToL2 (actualOriginalTransverseFourierTest m
      (actualComplexProductPositive h (Fin.castAdd m (1 : Fin 2))
        (transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2))) k hk v) a ξ))
      (actualComplexTestToL2 (actualOriginalTransverseFourierTest m v a ξ))).im = 0 := by
  rw [actualOriginalTransverseFourierTest_product_intertwining]
  exact actualComplexOneDimensionalFourierFiber_self_inner_im h (h^2*‖ξ‖^2) _
    (actual_fast_fiber_coefficient_contDiff h k hk) _

theorem actualOriginalTransverseFourierTest_four_estimates
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ s,κ≤k s) (hupper : ∀ s,|k s|≤C)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (ξ : Space m) :
    let w := actualOriginalTransverseFourierTest m v a ξ
    let F := actualOriginalTransverseFourierTest m
      (actualComplexProductPositive h (Fin.castAdd m (1 : Fin 2))
        (transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2))) k hk v) a ξ
    ((h^2*‖ξ‖^2)*κ*‖actualComplexTestToL2 w‖^2 ≤
        inner ℝ (actualComplexTestToL2 F) (actualComplexTestToL2 w) ∧
      inner ℝ (actualComplexTestToL2 F) (actualComplexTestToL2 w) ≤
        ‖actualComplexTestToL2 F‖*‖actualComplexTestToL2 w‖) ∧
    (h^2*‖ξ‖^2)*‖actualComplexTestToL2 w‖ ≤ κ⁻¹*‖actualComplexTestToL2 F‖ ∧
    ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative 0
      (actualComplexCoordinateTestDerivative 0 w))‖ ≤ (1+C/κ)*‖actualComplexTestToL2 F‖ ∧
    (h^2*‖ξ‖^2)*‖actualComplexTestToL2
      (h • actualComplexCoordinateTestDerivative 0 w)‖^2 ≤ κ⁻¹*‖actualComplexTestToL2 F‖^2 := by
  dsimp only
  rw [actualOriginalTransverseFourierTest_product_intertwining]
  exact actualComplexOneDimensionalFourierFiber_estimates h (h^2*‖ξ‖^2)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) _ (actual_fast_fiber_coefficient_contDiff h k hk)
    κ C hκ hC (fun p => hlower (p 0/h)) (fun p => hupper (p 0/h)) _

end WeightedCalderon.TransverseFourier
end
