module
public import ActualComplexProductPositive
/-! Exact full non-first-coordinate Hessian decomposition for the genuine
complex compact-test L2 norms. Both mixed orders are retained. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actualComplexCoordinateTestDerivative_commute {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} (i j : Fin n)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    actualComplexCoordinateTestDerivative i (actualComplexCoordinateTestDerivative j v) =
      actualComplexCoordinateTestDerivative j (actualComplexCoordinateTestDerivative i v) := by
  apply actualComplexTest_eq_of_projections
  · simpa only [actualComplexCoordinateTestDerivative_projection] using
      coordinateTestDerivative_apply_commute i j (TestFunction.postcompCLM Complex.reCLM v)
  · simpa only [actualComplexCoordinateTestDerivative_projection] using
      coordinateTestDerivative_apply_commute i j (TestFunction.postcompCLM Complex.imCLM v)

theorem actual_transverseIndices_sum_real (m : ℕ) (F : Fin (2+m) → ℝ) :
    (∑ i ∈ transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2)), F i) =
      ∑ j : Fin m, F (Fin.natAdd 2 j) := by
  classical
  let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
  let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
  have hba : b≠a := by
    intro h
    have hv := congrArg Fin.val h
    change (1 : ℕ)=0 at hv
    omega
  have h1 := Finset.sum_erase_add Finset.univ F (a := a) (Finset.mem_univ a)
  have h2 := Finset.sum_erase_add (Finset.univ.erase a) F (a := b)
    (Finset.mem_erase.mpr ⟨hba,Finset.mem_univ b⟩)
  have hsum : (∑ i : Fin (2+m), F i) =
      F a+F b+(∑ j : Fin m, F (Fin.natAdd 2 j)) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.sum_univ_two]
    rfl
  change (∑ i ∈ (Finset.univ.erase a).erase b, F i) = _
  linear_combination h1+h2+hsum

theorem actual_original_nonfirst_hessian_energy_decomposition
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
    let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
    (∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a,
      ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative i
        (actualComplexCoordinateTestDerivative j v))‖^2) =
      ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative b
        (actualComplexCoordinateTestDerivative b v))‖^2+
      2*(∑ i : Fin m, ‖actualComplexTestToL2 (h^2 •
        actualComplexCoordinateTestDerivative (Fin.natAdd 2 i)
          (actualComplexCoordinateTestDerivative b v))‖^2)+
      (∑ ij : Fin m × Fin m, ‖actualComplexTestToL2 (h^2 •
        actualComplexCoordinateTestDerivative (Fin.natAdd 2 ij.1)
          (actualComplexCoordinateTestDerivative (Fin.natAdd 2 ij.2) v))‖^2) := by
  classical
  let a : Fin (2+m) := Fin.castAdd m (0 : Fin 2)
  let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
  let I := transverseIndices a b
  let E : Fin (2+m) → Fin (2+m) → ℝ := fun i j =>
    ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative i
      (actualComplexCoordinateTestDerivative j v))‖^2
  have hSym (i j) : E i j = E j i := by
    unfold E
    rw [actualComplexCoordinateTestDerivative_commute i j v]
  have hba : b≠a := by
    intro he
    have hv := congrArg Fin.val he
    change (1 : ℕ)=0 at hv
    omega
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba,Finset.mem_univ b⟩
  have hbI : b ∉ I := by simp [I,transverseIndices]
  have hJ : Finset.univ.erase a = insert b I := (Finset.insert_erase hb).symm
  have hCross : (∑ i ∈ I, E b i) = ∑ i ∈ I, E i b :=
    Finset.sum_congr rfl (fun i _ => hSym b i)
  have hBT : (∑ i ∈ I, E i b) = ∑ i : Fin m, E (Fin.natAdd 2 i) b :=
    actual_transverseIndices_sum_real m (fun i => E i b)
  have hTT : (∑ i ∈ I, ∑ j ∈ I, E i j) =
      ∑ ij : Fin m × Fin m, E (Fin.natAdd 2 ij.1) (Fin.natAdd 2 ij.2) := by
    calc
      _ = ∑ i : Fin m, ∑ j ∈ I, E (Fin.natAdd 2 i) j :=
        actual_transverseIndices_sum_real m (fun i => ∑ j ∈ I, E i j)
      _ = ∑ i : Fin m, ∑ j : Fin m, E (Fin.natAdd 2 i) (Fin.natAdd 2 j) :=
        Finset.sum_congr rfl (fun i _ => actual_transverseIndices_sum_real m
          (fun j => E (Fin.natAdd 2 i) j))
      _ = _ := by rw [Fintype.sum_prod_type]
  change (∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a, E i j) =
    E b b+2*(∑ i : Fin m, E (Fin.natAdd 2 i) b)+
      (∑ ij : Fin m × Fin m, E (Fin.natAdd 2 ij.1) (Fin.natAdd 2 ij.2))
  rw [hJ]
  simp only [Finset.sum_insert hbI,Finset.sum_add_distrib]
  rw [hCross,hBT,hTT]
  ring

end WeightedCalderon.TransverseFourier
end
