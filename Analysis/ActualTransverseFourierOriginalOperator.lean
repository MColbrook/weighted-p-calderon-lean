module
public import ActualTransverseFourierCoordinateSlice
public import ActualTransverseFourierProductIntertwining
/-! Literal original H_h on the SAME constructed first-two/transverse slices.
All coordinate derivative and operator identities are derived. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem actual_joint_second_unfold
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Type} (f : P × EuclideanSpace ℝ ι → ℂ) (q v w : P × EuclideanSpace ℝ ι) :
    actualJointDirectionalDerivative w (actualJointDirectionalDerivative v f) q =
      fderiv ℝ (fun r => fderiv ℝ f r v) q w := rfl

private theorem actual_original_test_second {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)}
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (i j : Fin n) (x : Space n) :
    actualComplexCoordinateTestDerivative j (actualComplexCoordinateTestDerivative i v) x =
      fderiv ℝ (fun r => fderiv ℝ (v : Space n → ℂ) r
        (EuclideanSpace.basisFun (Fin n) ℝ i)) x
        (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  rw [actualComplexCoordinateTestDerivative_apply]
  have heq : (actualComplexCoordinateTestDerivative i v : Space n → ℂ) =
      (fun r => fderiv ℝ (v : Space n → ℂ) r (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
    funext fun r => actualComplexCoordinateTestDerivative_apply i v r
  rw [heq]

private theorem actual_test_sum_apply {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)} {σ : Type}
    (s : Finset σ) (F : σ → TestFunction Ω ℂ (⊤ : ℕ∞)) (x : Space n) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi,add_apply,ih]

theorem actual_original_slice_bb_second
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (q : Space 1 × Space m) :
    let e : Space 1 × Space m := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    actualJointDirectionalDerivative e (actualJointDirectionalDerivative e
      (actualProductCoordinateSlice m v a)) q =
      actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2))
        (actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2)) v)
        ((actualProductCoordinateSplit m).symm ((a,q.1),q.2)) := by
  dsimp only
  rw [actual_joint_second_unfold,actual_original_test_second]
  have h := actualProductCoordinateSlice_second m v v.contDiff a q
    (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
  simpa only [actualProductCoordinateSplit_symm_b_axis] using h

theorem actual_original_slice_tt_second
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (q : Space 1 × Space m) (i j : Fin m) :
    actualJointDirectionalDerivative (0,EuclideanSpace.basisFun (Fin m) ℝ i)
      (actualJointDirectionalDerivative (0,EuclideanSpace.basisFun (Fin m) ℝ j)
        (actualProductCoordinateSlice m v a)) q =
      actualComplexCoordinateTestDerivative (Fin.natAdd 2 i)
        (actualComplexCoordinateTestDerivative (Fin.natAdd 2 j) v)
        ((actualProductCoordinateSplit m).symm ((a,q.1),q.2)) := by
  rw [actual_joint_second_unfold,actual_original_test_second]
  have h := actualProductCoordinateSlice_second m v v.contDiff a q
    (0,EuclideanSpace.basisFun (Fin m) ℝ j) (0,EuclideanSpace.basisFun (Fin m) ℝ i)
  simpa only [actualProductCoordinateSplit_symm_transverse_axis] using h

theorem actual_original_slice_bt_second
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (q : Space 1 × Space m) (i : Fin m) :
    let e : Space 1 × Space m := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    actualJointDirectionalDerivative (0,EuclideanSpace.basisFun (Fin m) ℝ i)
      (actualJointDirectionalDerivative e (actualProductCoordinateSlice m v a)) q =
      actualComplexCoordinateTestDerivative (Fin.natAdd 2 i)
        (actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2)) v)
        ((actualProductCoordinateSplit m).symm ((a,q.1),q.2)) := by
  dsimp only
  rw [actual_joint_second_unfold,actual_original_test_second]
  have h := actualProductCoordinateSlice_second m v v.contDiff a q
    (EuclideanSpace.basisFun (Fin 1) ℝ 0,0) (0,EuclideanSpace.basisFun (Fin m) ℝ i)
  simpa only [actualProductCoordinateSplit_symm_b_axis,
    actualProductCoordinateSplit_symm_transverse_axis] using h

theorem actual_transverseIndices_sum (m : ℕ) (F : Fin (2+m) → ℂ) :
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

theorem actual_original_productPositive_coordinate_slice
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) :
    actualProductPositiveFamily h (fun p : Space 1 => k (p 0/h))
      (actualProductCoordinateSlice m v a) =
      actualProductCoordinateSlice m
        (actualComplexProductPositive h (Fin.castAdd m (1 : Fin 2))
          (transverseIndices (Fin.castAdd m (0 : Fin 2)) (Fin.castAdd m (1 : Fin 2))) k hk v) a := by
  funext q
  let x : Space (2+m) := (actualProductCoordinateSplit m).symm ((a,q.1),q.2)
  let b : Fin (2+m) := Fin.castAdd m (1 : Fin 2)
  let I := transverseIndices (Fin.castAdd m (0 : Fin 2)) b
  have hs : (∑ j : Fin m, actualJointDirectionalDerivative
      (0,EuclideanSpace.basisFun (Fin m) ℝ j)
      (actualJointDirectionalDerivative (0,EuclideanSpace.basisFun (Fin m) ℝ j)
        (actualProductCoordinateSlice m v a)) q) =
      ∑ i ∈ I, actualComplexCoordinateTestDerivative i
        (actualComplexCoordinateTestDerivative i v) x := by
    calc
      _ = ∑ j : Fin m, actualComplexCoordinateTestDerivative (Fin.natAdd 2 j)
          (actualComplexCoordinateTestDerivative (Fin.natAdd 2 j) v) x :=
        Finset.sum_congr rfl (fun j _ => actual_original_slice_tt_second m v a q j j)
      _ = _ := (actual_transverseIndices_sum m
        (fun i => actualComplexCoordinateTestDerivative i (actualComplexCoordinateTestDerivative i v) x)).symm
  have hOp := congrArg (fun w : TestFunction Ω ℂ (⊤ : ℕ∞) => w x)
    (actualComplexProductPositive_literal h b I k hk v)
  have hkx : fastCoefficient k h b x = k (q.1 0/h) := by
    simp only [fastCoefficient,scaledCoordinate_apply,x,b,actualProductCoordinateSplit_symm_second]
  unfold actualProductPositiveFamily actualTransverseLaplacian
  rw [actual_original_slice_bb_second,hs]
  change (-Complex.ofReal (h^2))*actualComplexCoordinateTestDerivative b
      (actualComplexCoordinateTestDerivative b v) x+
      (Complex.ofReal (k (q.1 0/h))*(-Complex.ofReal (h^2)))*
        (∑ i ∈ I, actualComplexCoordinateTestDerivative i
          (actualComplexCoordinateTestDerivative i v) x) =
    actualComplexProductPositive h b I k hk v x
  rw [hOp]
  simp only [add_apply,smul_apply,actualComplexTestMultiplier_apply,
    Finset.sum_apply,actual_test_sum_apply,RCLike.real_smul_eq_coe_mul,hkx]
  push_cast
  ring_nf
  congr 1 <;> ac_rfl

end WeightedCalderon.TransverseFourier
end
