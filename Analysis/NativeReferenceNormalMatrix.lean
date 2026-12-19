module

public import NativeReferenceNormalEquation
public import NativeNormalSkewCoefficient
public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivatives

/-! Literal native matrix/load algebra of the reference-normal equation.
The source is the ORIGINAL scalar-L2-load weak flux equation. Actual
native main/reference chain-row equalities transform the proved full-H1
reference identity into the displayed nonsymmetric matrix equation.
The load is CONSTRUCTED from genuine bounded coefficient multipliers and
the actual datum Hessian rows, not supplied as an equation certificate.
This is a generic algebraic assembly: downstream source constructors must
derive its true chain-row/trace hypotheses from the actual nonlinear flux.
No symmetry, energy estimate or boundary regularity is inferred.
Reuse attributed native flux/trace, Lp multiplication and finite real
inner-product algebra. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

def nativeDatumNormalLoad {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n → Fin n → DerivLp n ∞ Ω) (H : WkpSpaceOn n 2 2 Ω)
    (f : DerivLp n 2 Ω) (k i : Fin n) : DerivLp n 2 Ω :=
  (if i=k then f+∑ l,∑ j,multiplicationCoefficientOperator B l j
    (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM l H)) else 0)+
      ∑ j,(multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k H))-
          multiplicationCoefficientOperator B i j
            (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k H)))

theorem native_reference_normal_matrix_equation {m : ℕ}
    (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hweak : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (hzero : ∀ i : Fin (m+1),i ≠ Fin.last m → Q i-S i ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (hmain : ∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i)=
      ∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) N+
          wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM (Fin.last m) H)))
    (href : ∀ i k,wkpCoordinateCLM (singleDerivIndex (m+1) k) (S i)=
      multiplicationCoefficientOperator B i (Fin.last m) (wkpCoordinateCLM (singleDerivIndex (m+1) k) N)+
        ∑ j,multiplicationCoefficientOperator B i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM k H)))
    (v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    nativeMatrixBilinear (nativeNormalSkewCoefficient A B (Fin.last m))
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) N)
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v)=
        -(∑ i,⟪nativeDatumNormalLoad A B H f (Fin.last m) i,
          wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ) := by
  let k := Fin.last m
  let X := fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) N
  let Y := fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v
  let Z := fun l j => wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM l H)
  let D : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    ∑ l,∑ j,multiplicationCoefficientOperator B l j (Z l j)
  have hFterm (i : Fin (m+1)) :
      ⟪nativeDatumNormalLoad A B H f k i,Y i⟫_ℝ=
        (if i=k then ⟪f+D,Y i⟫_ℝ else 0)+
          ∑ j,(⟪multiplicationCoefficientOperator A i j (Z k j),Y i⟫_ℝ-
            ⟪multiplicationCoefficientOperator B i j (Z k j),Y i⟫_ℝ) := by
    by_cases hi : i=k <;>
      simp only [nativeDatumNormalLoad,k,hi,ite_true,ite_false,
        inner_add_left,inner_sub_left,inner_zero_left,sum_inner,D,Z]
  have hFexpand : (∑ i,⟪nativeDatumNormalLoad A B H f k i,Y i⟫_ℝ)=
      ⟪f,Y k⟫_ℝ+(∑ l,∑ j,⟪multiplicationCoefficientOperator B l j (Z l j),Y k⟫_ℝ)+
        (∑ i,∑ j,⟪multiplicationCoefficientOperator A i j (Z k j),Y i⟫_ℝ)-
          ∑ i,∑ j,⟪multiplicationCoefficientOperator B i j (Z k j),Y i⟫_ℝ := by
    simp_rw [hFterm,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ,ite_true,inner_add_left,D,sum_inner]
    ring
  have hnat := native_halfspace_reference_normal_flux_equation_all_H1 Q S f hweak hzero v
  simp only [hmain,href,map_add,inner_add_left,sum_inner,
    Finset.sum_add_distrib,Finset.sum_sub_distrib] at hnat
  change nativeMatrixBilinear (nativeNormalSkewCoefficient A B k) X Y=
    -(∑ i,⟪nativeDatumNormalLoad A B H f k i,Y i⟫_ℝ)
  rw [nativeNormalSkewCoefficient_form,hFexpand]
  unfold nativeMatrixBilinear
  dsimp only [X,Y,Z,k] at *
  linarith only [hnat]

end WeightedCalderon.CriticalRegularity
