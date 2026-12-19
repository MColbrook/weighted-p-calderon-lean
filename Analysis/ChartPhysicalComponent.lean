module

public import ChartGradientTraceCombination
public import ShiftedChartWeakFlux
public import NativeSmoothDatumShift

/-!
# Actual chart-Jacobian H1 combination is the physical component pullback

The literal H2 chart base determines its lower H1 graph by genuine weak
uniqueness.  The actual localized pullback chain rule reconstructs the
physical gradient on the true cutoff core.  The compact Jacobian finite
combination is therefore a genuine H1 representative of the desired
physical weak component, not a supplied trace/gradient identity.  Outside
the compact component cutoff it is genuinely zero.  No continuous state,
gradient, pointwise derivative or physical-component certificate is used.
Author: Codex AI.  Reuse: PDEAtlas Team Apache-2.0
actual localized H10 pullback/weak chain rule and native base uniqueness;
Mathlib adjoint/coordinate identities, with the finite-coordinate pattern
attributed to the pinned Piola source.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity SobolevSpace.WeakChangeOfVariables
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_adjoint_coordinate {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    T.adjoint w i=∑ j : Fin n,w j*(T (EuclideanSpace.single i 1)) j := by
  rw [← EuclideanSpace.inner_basisFun_real (i := i) (x := T.adjoint w)]
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply,EuclideanSpace.basisFun_apply,RCLike.inner_apply,conj_trivial,mul_comm]

 theorem compactGradientCombination_base_ae {m : ℕ}
    (β : Fin (m+1) → _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))) :
    (wkpBaseCoordinateCLM (compactGradientCombination β W) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun y => ∑ j : Fin (m+1),β j y*wkpBaseCoordinateCLM (partialDerivCLM j W) y := by
  simp only [compactGradientCombination,map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin (m+1) => wkpBaseCoordinateCLM (cutoffCLM (β j) (partialDerivCLM j W))),
    ae_all_iff.mpr (fun j => cutoffCLM_base_apply_ae (β j) (partialDerivCLM j W))]
    with y hs hm
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => hm j

 theorem chartJacobianCombination_base_ae {m : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (i : Fin (m+1)) (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))) :
    (wkpBaseCoordinateCLM (compactGradientCombination (chartCoordinateCutoffTest e he hei ξ i) W) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun y => ξ.toFun y*(chartGradientMap e y (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y)) i := by
  have hrows : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ j : Fin (m+1),
      wkpBaseCoordinateCLM (partialDerivCLM j W) y=
        wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y j := by
    filter_upwards [wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)] with y hy
    intro j
    rw [native_first_field_base_eq_lower_coordinate]
    exact (hy j).symm
  filter_upwards [compactGradientCombination_base_ae (chartCoordinateCutoffTest e he hei ξ i) W,hrows]
    with y hy hr
  rw [hy]
  simp only [chartCoordinateCutoffTest_apply,chartGradientMap]
  rw [actual_adjoint_coordinate,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    have hb : (chartCoordinateCutoffTest e he hei ξ i j) y=
        ξ.toFun y*(fderiv ℝ (fun x => e x) (e.symm y) (EuclideanSpace.single i 1)) j := rfl
    rw [hb,hr j]
    ring

 theorem actual_chart_H2_lower_eq_localized_pullback {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (he : ContDiff ℝ 1 e) (hei : ContDiff ℝ 1 e.symm)
    (hTarget : Bornology.IsBounded e.target)
    (hflat : ∀ x ∈ e.source,x ∈ Ω ↔ e x ∈ HalfSpace.upper n)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ e.target) (u : H10SpaceOn n Ω)
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] fun y => η.toFun y*baseCoordCLM u (e.symm y)) :
    lowerOrderCLM (by omega : 1 ≤ 2) W=
      (localizedHalfSpacePullbackCLM hΩ he hei hTarget hflat η hη u : WkpSpaceOn n 1 2 (HalfSpace.upper n)) := by
  apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper n)
  apply Lp.ext
  have hp := localizedHalfSpacePullbackCLM_base_ae hΩ he hei hTarget hflat η hη u
  filter_upwards [hbase,hp,ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hw hp hy
  change wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y=
    baseCoordCLM (localizedHalfSpacePullbackCLM hΩ he hei hTarget hflat η hη u) y
  rw [hw,hp]
  by_cases hzero : η.toFun y=0
  · simp only [hzero,zero_mul]
  · have hyt : y ∈ e.target := hη (subset_tsupport η.toFun hzero)
    have hxΩ : e.symm y ∈ Ω := (hflat (e.symm y) (e.map_target hyt)).mpr (by rwa [e.right_inv hyt])
    rw [Set.indicator_of_mem hxΩ]

 theorem actual_chartJacobianCombination_physical_component {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} (hΩ : MeasurableSet Ω)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hTarget : Bornology.IsBounded e.target)
    (hflat : ∀ x ∈ e.source,x ∈ Ω ↔ e x ∈ HalfSpace.upper (m+1))
    (η ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ e.target) (u : H10SpaceOn (m+1) Ω)
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fun y => η.toFun y*baseCoordCLM u (e.symm y))
    {K : Set (EuclideanSpace ℝ (Fin (m+1)))} (hξ : tsupport ξ.toFun ⊆ K)
    (hcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1) (i : Fin (m+1)) :
    (wkpBaseCoordinateCLM (compactGradientCombination (chartCoordinateCutoffTest e he hei ξ i) W) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun y => ξ.toFun y*derivCoordCLM i u (e.symm y) := by
  have he1 : ContDiff ℝ 1 e := he.of_le (by simp)
  have hei1 : ContDiff ℝ 1 e.symm := hei.of_le (by simp)
  have hWeq := actual_chart_H2_lower_eq_localized_pullback hΩ e he1 hei1 hTarget hflat η hη u W hbase
  have hg := WeightedCalderon.Extension.chartGradientMap_localizedPullback_ae_on_core
    hΩ e he1 hei1 hTarget hflat η hη u hcore
  filter_upwards [chartJacobianCombination_base_ae e he hei ξ i W,hg] with y hy hgy
  rw [hy]
  by_cases hzero : ξ.toFun y=0
  · simp only [hzero,zero_mul]
  · have hyK : y ∈ K := hξ (subset_tsupport ξ.toFun hzero)
    have hm : chartGradientMap e y (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y)=
        WithLp.toLp 2 (fun j => derivCoordCLM j u (e.symm y)) := by
      rw [hWeq]
      exact hgy hyK
    rw [hm]

end WeightedCalderon.CriticalRegularity
