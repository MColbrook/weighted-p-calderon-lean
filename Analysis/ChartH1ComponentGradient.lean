module

public import ChartPhysicalComponent
public import PDE.Spaces.Sobolev.Calculus.Pullback.FirstOrder.GraphOperator
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Restriction

/-!
# Actual H1 chain rule for a localized physical component

Unlike the affine scalar zero-trace pullback, the physical component may
have a nonzero boundary trace. The genuine bounded H1 pullback is therefore
constructed on the restricted chart. Its actual base equals the given
localized component base; native weak-graph uniqueness identifies their
cutoff graphs. The actual derivative rule then holds on the locally-one core.
Author: Codex AI; reuse PDEAtlas Team Apache-2.0
bounded W1p pullback, actual domain restriction/product rule and weak-graph
injectivity, with Mathlib genuine restricted AE change of variables.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE
open scoped ENNReal NNReal RealInnerProductSpace Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_H1_localized_inverse_chainRule {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (he : ContDiff ℝ 1 E) (hei : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hsource : E.source ⊆ HalfSpace.upper n) (htarget : E.target ⊆ Ω)
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (u : WkpSpaceOn n 1 2 Ω) (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hZ : (wkpBaseCoordinateCLM Z : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] fun y => ξ.toFun y*wkpBaseCoordinateCLM u (E y))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1) :
    ∀ᵐ y ∂domainMeasure n E.source,y ∈ K → ∀ j : Fin n,
      Z.val (singleDerivIndex n j) y=
        ∑ l : Fin n,u.val (singleDerivIndex n l) (E y)*
          (fderiv ℝ (fun x => E x) y (EuclideanSpace.single j 1)) l := by
  let w := restrictCLM E.open_target.measurableSet htarget u
  let P := boundedW1pPullbackCLM (p := 2) he hei hTarget w
  let R := restrictCLM E.open_source.measurableSet hsource Z
  have hu (α : DerivIndex n 1) :
      (fun y => w.val α (E y)) =ᵐ[domainMeasure n E.source]
        fun y => u.val α (E y) :=
    (quasiMeasurePreserving_partialHomeomorph he hei).ae_eq_comp
      (restrictCLM_apply_ae E.open_target.measurableSet htarget u α)
  have hP : (wkpBaseCoordinateCLM P : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n E.source] fun y => wkpBaseCoordinateCLM u (E y) := by
    have hb := boundedW1pPullbackCLM_base_ae (p := 2) he hei hTarget w
    filter_upwards [hb,hu (baseIndex n 1)] with y hy hyu
    exact hy.trans hyu
  have heq : R=cutoffCLM ξ P := by
    apply wkpBaseCoordinateCLM_injective E.open_source
    apply Lp.ext
    filter_upwards [restrictCLM_apply_ae E.open_source.measurableSet hsource Z (baseIndex n 1),
      ae_restrict_of_ae_restrict_of_subset hsource hZ,cutoffCLM_base_apply_ae ξ P,hP] with y hr hz hc hp
    change R.val (baseIndex n 1) y=(cutoffCLM ξ P).val (baseIndex n 1) y
    change Z.val (baseIndex n 1) y=ξ.toFun y*u.val (baseIndex n 1) (E y) at hz
    change P.val (baseIndex n 1) y=u.val (baseIndex n 1) (E y) at hp
    rw [hr,hz,hc,hp]
  have hR (j : Fin n) :
      (R.val (singleDerivIndex n j) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n E.source] Z.val (singleDerivIndex n j) :=
    restrictCLM_apply_ae E.open_source.measurableSet hsource Z (singleDerivIndex n j)
  have hPc (j : Fin n) := cutoffCLM_singleDeriv_apply_ae ξ P j
  have hPd (j : Fin n) := boundedW1pPullbackCLM_derivative_ae (p := 2) he hei hTarget w j
  filter_upwards [ae_all_iff.2 hR,ae_all_iff.2 hPc,ae_all_iff.2 hPd,
    ae_all_iff.2 (fun l => hu (singleDerivIndex n l))] with y hr hc hp hu hyK j
  have hvalue : ξ.toFun y=1 := (hcore y hyK).eq_of_nhds
  have hzero : iteratedPartialDeriv [j] ξ.toFun y=0 := by
    change fderiv ℝ ξ.toFun y (EuclideanSpace.single j 1)=0
    rw [(hcore y hyK).fderiv_eq]
    simp
  calc
    Z.val (singleDerivIndex n j) y=R.val (singleDerivIndex n j) y := (hr j).symm
    _ = (cutoffCLM ξ P).val (singleDerivIndex n j) y :=
      congrArg (fun T : WkpSpaceOn n 1 2 E.source => T.val (singleDerivIndex n j) y) heq
    _ = ξ.toFun y*P.val (singleDerivIndex n j) y+
        iteratedPartialDeriv [j] ξ.toFun y*P.val (baseIndex n 1) y := hc j
    _ = P.val (singleDerivIndex n j) y := by rw [hvalue,hzero];ring
    _ = ∑ l : Fin n,w.val (singleDerivIndex n l) (E y)*(∂[j] (fun x => E x)) y l := hp j
    _ = ∑ l : Fin n,u.val (singleDerivIndex n l) (E y)*
        (fderiv ℝ (fun x => E x) y (EuclideanSpace.single j 1)) l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hu l]
      rfl

end WeightedCalderon.CriticalRegularity
