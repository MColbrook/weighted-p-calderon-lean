module

public import NativeNaturalNormalEquation

/-! True reference-flux natural normal equation against ALL native H1 tests.
Only the ORIGINAL scalar-L2-load weak equation for actual H1 rows Q is
assumed. Actual H1 reference rows S need only make Q_i-S_i genuine H10
in the transverse directions. Their real L2 divergence constructs the
shifted scalar load and the proved natural normal law applies to Q-S.
The result retains the EXACT reference skew pairings; no differentiated
source, reference equation, boundary trace, conormal law or energy bound
is supplied. This is the native weak identity needed before a reference
chain rule turns the correction into a bounded skew matrix. Actual
source realization and boundary oscillation remain separate.
Reuse attributed actual weak derivative/H10 density/native flux proofs.
New assembly Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_reference_normal_flux_equation_all_H1 {m : ℕ}
    (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hQ : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (hzero : ∀ i : Fin (m+1),i ≠ Fin.last m → Q i-S i ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (∑ i,⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i),
      wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ)=
      -⟪f,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) v⟫_ℝ+
        ∑ i,(⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (S i),
          wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ-
            ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) (S i),
              wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) v⟫_ℝ) := by
  let R := fun i => Q i-S i
  let D : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    ∑ i,wkpCoordinateCLM (singleDerivIndex (m+1) i) (S i)
  have hR (w : H10SpaceOn (m+1) (HalfSpace.upper (m+1))) :
      (∑ i,⟪wkpBaseCoordinateCLM (R i),derivCoordCLM i w⟫_ℝ)=⟪f+D,baseCoordCLM w⟫_ℝ := by
    simp only [R,map_sub,inner_sub_left,Finset.sum_sub_distrib]
    rw [hQ w]
    simp_rw [native_H1_firstDerivative_H10_pairing]
    simp only [Finset.sum_neg_distrib,sub_neg_eq_add,inner_add_left,D,sum_inner]
  have hn := native_halfspace_normal_flux_equation_all_H1 R (f+D) hR hzero v
  simp only [R,map_sub,inner_sub_left,inner_add_left,D,sum_inner,
    Finset.sum_sub_distrib] at hn
  rw [Finset.sum_sub_distrib]
  linarith

end WeightedCalderon.CriticalRegularity
