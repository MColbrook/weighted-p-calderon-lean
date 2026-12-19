module
public import PDE.Elliptic.Regularity.Boundary.H2.TangentialDifferenceQuotient
public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivatives
public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.Operators
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.StrongDerivative

/-! True global H2 difference quotients converge in the full H1 graph.
Each actual weak row is a global H1 slice. Its genuine strong L2 quotient
limit and finite-coordinate graph norm convergence give the full H1 limit.
No pointwise or classical derivative representative is assumed.
Reuse: PDEAtlas Team Apache-2.0 actual strong L2 derivative theorem and
finite-row argument from TangentialDifferenceQuotient; immutable commit
5667695a5658fd715b2b0066e961f33fe056b258. This global assembly removes
halfspace/trace/tangential restrictions because all translations are global.
New proof assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal RealInnerProductSpace Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

 theorem tendsto_global_H2_differenceQuotientH1 {n : ℕ}
    (U : WkpSpaceOn n 2 2 (univ : Set (EuclideanSpace ℝ (Fin n))))
    (k : Fin n) (h : ℕ → ℝ) (hzero : Tendsto h atTop (𝓝 0))
    (hne : ∀ i,h i ≠ 0) :
    Tendsto (fun i => differenceQuotientH1 k (h i) (lowerOrderCLM (by omega : 1 ≤ 2) U))
      atTop (𝓝 (partialDerivCLM k U)) := by
  let u := lowerOrderCLM (by omega : 1 ≤ 2) U
  let Uk := partialDerivCLM k U
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun m => ‖(((differenceQuotientH1 k (h m) u : WkpSpaceOn n 1 2 univ) :
    WkpAmbientOn n 1 2 univ)-(Uk : WkpAmbientOn n 1 2 univ))‖) atTop (𝓝 0)
  refine tendsto_piLp_norm_of_forall (p := (2 : ENNReal)) (by norm_num) fun q => ?_
  have hq : q.toList.length+1≤2 := by simpa using Nat.add_le_add_right q.toList_length_le 1
  let Vq := derivativeWordCLM (n := n) (m := 2) (r := 1) (p := 2)
    (Ω := (univ : Set (EuclideanSpace ℝ (Fin n)))) q.toList hq U
  have hcoord := tendsto_differenceQuotientL2_base k Vq h hzero hne
  rw [show (Vq.val (baseIndex n 1) : DerivLp n 2 univ)=u.val q by simp [Vq,u],
    show (Vq.val (singleDerivIndex n k) : DerivLp n 2 univ)=Uk.val q from
      congrArg U.val (derivativeWordIndex_eq_of_perm _ _ _ _ _ _ (by simp))] at hcoord
  exact tendsto_iff_norm_sub_tendsto_zero.mp (hcoord.congr fun m =>
    (differenceQuotientH1_coordinate k (h m) u q).symm)

end WeightedCalderon.Extension
