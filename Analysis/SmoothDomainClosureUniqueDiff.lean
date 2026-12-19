module
public import SmoothTotalNormalMetricChart
public import PhysicalSignedInwardCompact
public import PhysicalLayerBoundaryDatumInvariance
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Genuine smooth physical domains have unique differentiability on their
whole closure. A true normal chart sends a closed halfspace with nonempty
interior into closure(Omega); its actual inverse derivative is onto. The
source-only normal-chart construction supplies every boundary chart.
No closure-differentiability certificate is assumed. Codex AI;
Mathlib convex tangent-cone/image proofs and accepted actual chart geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩

theorem smooth_total_normal_chart_uniqueDiffWithinAt_closure
    (Ω : Set (Space (m+1)))
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈Ω ↔ 0<z 0)
    (x : Space (m+1)) (hxT : x∈E.target) (hx : x∈closure Ω) :
    UniqueDiffWithinAt ℝ (closure Ω) x := by
  let S : Set (Space (m+1)) := {z | 0≤z 0}
  let q := E.symm x
  have hq : q∈E.source := E.map_target hxT
  have hqS : q∈S := physicalChart_normal_nonnegative_on_closure Ω E hSide hxT hx
  have hConv : Convex ℝ S := (convex_Ici (0:ℝ)).linear_preimage (EuclideanSpace.proj (0:Fin (m+1))).toLinearMap
  have hInt : (interior S).Nonempty := by
    refine ⟨axis (0:Fin (m+1)),?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hOpen : IsOpen {z : Space (m+1) | 0<z 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0:Fin (m+1))).continuous
    apply Filter.mem_of_superset (hOpen.mem_nhds (by simp [axis]))
    intro z hz
    change 0<z 0 at hz
    exact hz.le
  have hUD : UniqueDiffWithinAt ℝ (S∩E.source) q :=
    (uniqueDiffOn_convex hConv hInt q hqS).inter (E.open_source.mem_nhds hq)
  have hProd := openPartial_fderiv_inverse_product E.symm hEi hE x hxT
  have hDense : DenseRange (fderiv ℝ E q) := by
    apply Function.Surjective.denseRange
    intro v
    refine ⟨fderiv ℝ E.symm x v,?_⟩
    have h := congrArg (fun L : Space (m+1) →L[ℝ] Space (m+1) => L v) hProd
    simpa only [OpenPartialHomeomorph.symm_symm,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,q] using h
  have hImg := (hE.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt.uniqueDiffWithinAt hUD hDense
  have hSubset : E '' (S∩E.source)⊆closure Ω := by
    rintro y ⟨z,⟨hz0,hzS⟩,rfl⟩
    change 0≤z 0 at hz0
    rcases lt_or_eq_of_le hz0 with hp|hz
    · exact subset_closure ((hSide z hzS).mpr hp)
    · have hSideInv : ∀ y∈E.symm.source,y∈Ω ↔ 0<E.symm y 0 := by
        intro y hy
        simpa only [E.right_inv hy] using hSide (E.symm y) (E.map_target hy)
      have hb := inverse_chart_face_mem_frontier Ω E.symm (0:Fin (m+1))
        hSideInv z ⟨hzS,hz.symm⟩
      exact frontier_subset_closure hb
  have H := hImg.mono hSubset
  simpa only [q,E.right_inv hxT] using H

theorem smoothDomain_uniqueDiffOn_closure
    (D : SmoothBoundedDomain (m+1)) :
    UniqueDiffOn ℝ (closure (D.carrier : Set (Space (m+1)))) := by
  intro x hx
  by_cases hi : x∈(D.carrier : Set (Space (m+1)))
  · exact (D.carrier.isOpen.uniqueDiffWithinAt hi).mono subset_closure
  · have hb : x∈frontier (D.carrier : Set (Space (m+1))) := by
      rw [frontier, D.carrier.isOpen.interior_eq]
      exact ⟨hx,hi⟩
    have hg : SmoothMetric (univ : Set (Space (m+1))) (fun _ => (1:Mat (m+1))) :=
      ⟨fun _ _ => contDiffOn_const,fun _ _ => Matrix.PosDef.one⟩
    obtain ⟨E,hxE,hBs,hBt,hE,hEi,hG,hN,hSide⟩ :=
      exists_source_smooth_total_first_normal_chart D _ hg x hb
    exact smooth_total_normal_chart_uniqueDiffWithinAt_closure
      (D.carrier : Set (Space (m+1))) E hE hEi hSide x hxE hx

end WeightedCalderon.GreenSource
