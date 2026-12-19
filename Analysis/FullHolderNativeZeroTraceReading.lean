module
public import FullHolderClosedDomainC2Reading
public import ActualCompactNativeFiniteForcing
public import PDE.Spaces.Sobolev.Calculus.Differentiation.GradientRepresentative
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Fractional.Classical
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ZeroTrace
/-! Actual full closed Holder jets with literal zero frontier values give
genuine H10 states, with the same value and full weak gradient. The compact
C1 extension and real trace kernel are constructed / applied internally.
PDEAtlas trace and classical weak-graph uniqueness are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped Topology ENNReal Sobolev Gradient
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

theorem fullHolder1_exists_native_H10_of_zero_frontier
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin (m+1)))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) U]
    (r : EuclideanSpace ℝ (Fin (m+1)) → closure U)
    (hR : ∀ x∈U,(r x : EuclideanSpace ℝ (Fin (m+1)))=x)
    (a : ℝ) (f : FullHolder1 (closure U) (m+1) r U hU.isOpen a)
    (hZero : ∀ x : closure U,(x : EuclideanSpace ℝ (Fin (m+1)))∈frontier U →
      holderScalarValue (closure U) f.val.1 x=0) :
    ∃ W : H¹₀(U),
      (baseRepresentative (W : H¹(U)) =ᵐ[domainMeasure (m+1) U]
        fun x => holderScalarValue (closure U) f.val.1 (r x)) ∧
      ((wkpGradientCLM (W : H¹(U)) : EuclideanSpace ℝ (Fin (m+1)) →
        EuclideanSpace ℝ (Fin (m+1))) =ᵐ[domainMeasure (m+1) U]
        fun x => WithLp.toLp 2
          (fun i => holderScalarValue (closure U) (f.val.2 i) (r x))) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨F,hF,hFc,hFRead,hFDRead⟩ :=
    fullHolder1_exists_actual_compact_C1_scalar r hR a f
  obtain ⟨W,hRows,hBase⟩ :=
    WeightedCalderon.CriticalRegularity.exists_actual_compact_native_finite_forcing
      (Ω := U) F hF hFc
  have hGrad := wkpGradientCLM_ae_eq_gradient_of_contDiffOn
    hU.isOpen W hF.contDiffOn hBase
  have hFZero : ∀ x∈frontier U,F x=0 := by
    intro x hx
    exact (hFRead ⟨x,frontier_subset_closure hx⟩).trans (hZero _ hx)
  have hTrace : SobolevSpace.Trace.C1.trace W=0 := by
    apply Lp.ext
    have hClass := SobolevSpace.Trace.C1.Fractional.trace_apply_ae_of_contDiff
      W hF hBase
    filter_upwards [hClass,
      ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
        isClosed_frontier.measurableSet,
      Lp.coeFn_zero ℝ 2 (μ := surfaceMeasure U)] with x hx hfront h0
    exact hx.trans ((hFZero x hfront).trans h0.symm)
  have hMem := (SobolevSpace.Trace.C1.trace_eq_zero_iff_mem_H10 W).mp hTrace
  refine ⟨⟨W,hMem⟩,?_,?_⟩
  · filter_upwards [hBase,ae_restrict_mem hU.isOpen.measurableSet] with x hx hxin
    exact hx.trans ((hFRead ⟨x,subset_closure hxin⟩).trans
      (congrArg (holderScalarValue (closure U) f.val.1)
        (Subtype.ext (hR x hxin).symm)))
  · filter_upwards [hGrad,ae_restrict_mem hU.isOpen.measurableSet] with x hx hxin
    rw [hx]
    ext i
    rw [←PDE.fderiv_apply_single_one_eq_gradient_apply]
    rw [hFDRead ⟨x,subset_closure hxin⟩]
    rw [coordinateDifferential_apply_single]
    exact congrArg (holderScalarValue (closure U) (f.val.2 i))
      (Subtype.ext (hR x hxin).symm)

end WeightedCalderon.HolderBanach
end
