module

public import ChartFullGradientMatching
public import CompactChartGeometry

/-! Actual chart gradient range from the true physical gradient cap.
The inverse-chart germ gives the real inverse-adjoint identity, not a
supplied numerical singular-value certificate. Compact geometry selects
one positive multiplier before the unknown, its gradient budget, and all
regularization parameters. The genuine inverse-chart QMP and the already
proved full weak-gradient matching then transfer an actual physical AE
cap to the actual H2 target gradient. This is a local chart range result;
no boundary continuity or regularization-uniform derivative bound is
inferred. Reuse attributed Mathlib inverse-germ/Frechet/adjoint calculus,
PDEAtlas weak change of variables, and the actual affine source graphs.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem chartGradientMap_inverse_adjoint {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ E.target)
    (z : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun t => E.symm t) y).adjoint (chartGradientMap E y z)=z := by
  have hround : id =ᶠ[nhds y] (fun t => E (E.symm t)) :=
    Filter.eventually_of_mem (E.open_target.mem_nhds hy) (fun t ht => (E.right_inv ht).symm)
  have hd := ((hE.differentiable_one (E.symm y)).hasFDerivAt.comp y
    (hEi.differentiable_one y).hasFDerivAt).congr_of_eventuallyEq hround
  have hinv := hd.unique (hasFDerivAt_id y)
  simpa only [chartGradientMap,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply] using
      congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        T.adjoint z) hinv

theorem exists_actual_compact_chart_gradient_range {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target) :
    ∃ B : ℝ,0 < B ∧ ∀ y ∈ K,∀ z : EuclideanSpace ℝ (Fin n),
      ‖z‖ ≤ B*‖chartGradientMap E y z‖ := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (hEi.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max C 1,lt_max_of_lt_right one_pos,?_⟩
  intro y hy z
  calc
    ‖z‖ = ‖(fderiv ℝ (fun t => E.symm t) y).adjoint (chartGradientMap E y z)‖ := by
      rw [chartGradientMap_inverse_adjoint E hE hEi (hKt hy)]
    _ ≤ ‖(fderiv ℝ (fun t => E.symm t) y).adjoint‖*‖chartGradientMap E y z‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 1*‖chartGradientMap E y z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [LinearIsometryEquiv.norm_map]
      exact (hC y hy).trans (le_max_left C 1)

theorem actual_chart_full_gradient_range_of_physical_cap {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A.N) (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun ⊆ (A.chart a).target)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKt : K ⊆ (A.chart a).target)
    (hξcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (hηcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1)
    (B N : ℝ) (hB : 0 ≤ B)
    (hgeom : ∀ y ∈ K,∀ z : EuclideanSpace ℝ (Fin n),‖z‖≤B*‖chartGradientMap (A.chart a) y z‖)
    (hN : ∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤N)
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W=
      (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
        (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
        (A.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn n Ω) :
          WkpSpaceOn n 1 2 (HalfSpace.upper n))) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2)
        (W+nativeChartDatumH2 (A.chart a) hEi f0 hf0 η)) y‖≤B*N := by
  have hmatch := actual_chart_affine_H2_full_gradient_ae A hΩb a hEi f0 hf0 U G hG htrace
    ξ η hξtarget K hKt hξcore hηcore W hW
  have hcap := actual_inverse_chart_source_predicate_ae A a _ hN
  filter_upwards [hmatch,hcap] with y hm hc hy
  exact (hgeom y hy _).trans (by
    rw [hm hy]
    exact mul_le_mul_of_nonneg_left (hc (hKt hy)) hB)

end WeightedCalderon.CriticalRegularity
