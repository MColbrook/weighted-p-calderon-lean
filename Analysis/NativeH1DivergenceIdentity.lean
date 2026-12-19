module

public import NativeL2FluxDifferentiation
public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder
public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivatives

/-! Actual native flux divergence and zero-trace mixed pairings.
An H1 flux with the genuine scalar-load weak equation has its actual
L2 divergence equal to minus that load. No strong PDE is supplied.
The actual H10/H1 integration-by-parts theorem and stored weak-Hessian
symmetry also commute the two pairings against a zero-trace field,
without any boundary continuity or classical Hessian premise.
Reuse: PDEAtlas Team Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, actual native weak graphs,
H10 test density, weak derivative integration by parts and weak Hessian
word commutation. New assembly: Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem native_H1_firstDerivative_H10_pairing {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 2 Ω) (i : Fin n) (v : H10SpaceOn n Ω) :
    ⟪wkpBaseCoordinateCLM U,derivCoordCLM i v⟫_ℝ =
      -⟪wkpCoordinateCLM (singleDerivIndex n i) U,baseCoordCLM v⟫_ℝ := by
  apply weakDerivative_integrationByParts_H10
  simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
    U.property (singleDerivIndex n i)

theorem native_H1_flux_divergence_eq_neg_load {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (f : DerivLp n 2 Ω)
    (hQ : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ) :
    (∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i)) = -f := by
  let g : DerivLp n 2 Ω := (∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i))+f
  have hg (v : H10SpaceOn n Ω) : ⟪g,baseCoordCLM v⟫_ℝ=0 := by
    have h := hQ v
    simp_rw [native_H1_firstDerivative_H10_pairing] at h
    simp only [Finset.sum_neg_distrib] at h
    simp only [g,inner_add_left,sum_inner]
    linarith
  have hz : (fun y : DerivLp n 2 Ω => ⟪g,y⟫_ℝ)=(fun _ => 0) := by
    apply (baseCoordCLM_denseRange hΩ).equalizer (innerSL ℝ g).continuous continuous_const
    funext v
    exact hg v
  have hgg : ⟪g,g⟫_ℝ=0 := congrFun hz g
  have hg0 : g=0 := (inner_self_eq_zero).mp hgg
  change (∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i))+f=0 at hg0
  exact eq_neg_of_add_eq_zero_left hg0

theorem native_H10_H2_mixed_pairings_commute {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : H10SpaceOn n Ω) (V : WkpSpaceOn n 2 2 Ω) (i k : Fin n) :
    ⟪derivCoordCLM k Q,wkpBaseCoordinateCLM (partialDerivCLM i V)⟫_ℝ =
      ⟪derivCoordCLM i Q,wkpBaseCoordinateCLM (partialDerivCLM k V)⟫_ℝ := by
  have hi := native_H1_firstDerivative_H10_pairing (partialDerivCLM i V) k Q
  have hk := native_H1_firstDerivative_H10_pairing (partialDerivCLM k V) i Q
  have hess : wkpCoordinateCLM (singleDerivIndex n k) (partialDerivCLM i V)=
      wkpCoordinateCLM (singleDerivIndex n i) (partialDerivCLM k V) := by
    change V.val (derivativeWordIndex [i] _ (singleDerivIndex n k))=
      V.val (derivativeWordIndex [k] _ (singleDerivIndex n i))
    rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) i k (by norm_num)]
  rw [hess] at hi
  calc
    _ = ⟪wkpBaseCoordinateCLM (partialDerivCLM i V),derivCoordCLM k Q⟫_ℝ := real_inner_comm _ _
    _ = ⟪wkpBaseCoordinateCLM (partialDerivCLM k V),derivCoordCLM i Q⟫_ℝ := hi.trans hk.symm
    _ = _ := real_inner_comm _ _

end WeightedCalderon.CriticalRegularity
