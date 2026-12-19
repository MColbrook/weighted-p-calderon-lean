module

public import NativeReferenceNormalMatrix

/-! Literal reference-skew matrix equation for the TRUE full normal state.
Only transverse datum rows enter the reference; the datum's normal
derivative is already included in the unknown. The actual scalar L2
divergence load and BOTH real spatial-chain families are retained in a
constructed vector L2 load. No symmetry or vanishing spatial derivative
is assumed. This is a generic native algebraic assembly: downstream
actual nonlinear constructors must derive the displayed chain rows.
No source regularity estimate or cap-uniform budget is inferred here.
Reuse attributed actual all-H1 reference identity, genuine L-infinity
multipliers, exact skew form and finite Hilbert algebra. Codex AI
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

def nativeTangentDatumRow {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (H : WkpSpaceOn n 2 2 Ω) (k l j : Fin n) : DerivLp n 2 Ω :=
  if j=k then 0 else wkpCoordinateCLM (singleDerivIndex n l) (partialDerivCLM j H)

def nativeFullNormalLoad {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (H : WkpSpaceOn n 2 2 Ω)
    (f : DerivLp n 2 Ω) (GQ GS : Fin n → Fin n → DerivLp n 2 Ω)
    (k i : Fin n) : DerivLp n 2 Ω :=
  (if i=k then f+(∑ l,∑ j,multiplicationCoefficientOperator B l j (nativeTangentDatumRow H k l j))+
    (∑ l,GS l l) else 0)+GQ i k-GS i k-
      ∑ j,multiplicationCoefficientOperator B i j (nativeTangentDatumRow H k k j)

theorem native_full_normal_matrix_equation {m : ℕ}
    (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hweak : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (hzero : ∀ i : Fin (m+1),i ≠ Fin.last m → Q i-S i ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (hmain : ∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i)=
      (∑ j,multiplicationCoefficientOperator A i j (wkpCoordinateCLM (singleDerivIndex (m+1) j) N))+
        GQ i (Fin.last m))
    (href : ∀ i l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S i)=
      multiplicationCoefficientOperator B i (Fin.last m)
        (wkpCoordinateCLM (singleDerivIndex (m+1) l) N)+
          (∑ j,multiplicationCoefficientOperator B i j (nativeTangentDatumRow H (Fin.last m) l j))+
            GS i l)
    (v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    nativeMatrixBilinear (nativeNormalSkewCoefficient A B (Fin.last m))
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) N)
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v)=
        -(∑ i,⟪nativeFullNormalLoad B H f GQ GS (Fin.last m) i,
          wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ) := by
  let k := Fin.last m
  let X := fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) N
  let Y := fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v
  let Z := nativeTangentDatumRow H k
  let D : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    ∑ l,∑ j,multiplicationCoefficientOperator B l j (Z l j)
  let R : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) := ∑ l,GS l l
  have hFterm (i : Fin (m+1)) :
      ⟪nativeFullNormalLoad B H f GQ GS k i,Y i⟫_ℝ=
        (if i=k then ⟪f+D+R,Y i⟫_ℝ else 0)+
          ⟪GQ i k,Y i⟫_ℝ-⟪GS i k,Y i⟫_ℝ-
            ∑ j,⟪multiplicationCoefficientOperator B i j (Z k j),Y i⟫_ℝ := by
    by_cases hi : i=k <;>
      simp only [nativeFullNormalLoad,k,hi,ite_true,ite_false,
        inner_add_left,inner_sub_left,inner_zero_left,sum_inner,D,R,Z]
  have hFexpand : (∑ i,⟪nativeFullNormalLoad B H f GQ GS k i,Y i⟫_ℝ)=
      ⟪f,Y k⟫_ℝ+(∑ l,∑ j,⟪multiplicationCoefficientOperator B l j (Z l j),Y k⟫_ℝ)+
        (∑ l,⟪GS l l,Y k⟫_ℝ)+(∑ i,⟪GQ i k,Y i⟫_ℝ)-
          (∑ i,⟪GS i k,Y i⟫_ℝ)-
            ∑ i,∑ j,⟪multiplicationCoefficientOperator B i j (Z k j),Y i⟫_ℝ := by
    simp only [hFterm,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ,ite_true,inner_add_left,D,R,sum_inner]
  have hnat := native_halfspace_reference_normal_flux_equation_all_H1 Q S f hweak hzero v
  simp only [hmain,href,inner_add_left,sum_inner,
    Finset.sum_add_distrib,Finset.sum_sub_distrib] at hnat
  change nativeMatrixBilinear (nativeNormalSkewCoefficient A B k) X Y=
    -(∑ i,⟪nativeFullNormalLoad B H f GQ GS k i,Y i⟫_ℝ)
  rw [nativeNormalSkewCoefficient_form,hFexpand]
  unfold nativeMatrixBilinear
  dsimp only [X,Y,Z,k] at *
  linarith only [hnat]

end WeightedCalderon.CriticalRegularity
