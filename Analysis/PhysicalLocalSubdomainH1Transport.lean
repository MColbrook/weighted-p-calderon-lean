module
public import CompactPhysicalDiffeomorphismGerm
public import PhysicalH1PullbackInverse
import Mathlib.Tactic

/-! Genuine H1 transport on an ENTIRE bounded local physical subdomain.
The target is exactly the ORIGINAL map image of that subdomain.
Actual compact cutoff representatives construct the real bounded
smooth partial homeomorphism; actual weak graph uniqueness constructs
its inverse H1 map. Full literal metric energy and integrability are
transported for every state. No global whole-domain diffeomorphism,
desired exterior image, weak-chain, or source equality is assumed.
Codex AI; attributed actual compact germ,
PDEAtlas Sobolev graph and Mathlib locality/Jacobian proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables MeasureTheory Set Filter
open scoped Sobolev ENNReal ContDiff Matrix Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem exists_actual_global_smooth_local_subdomain_diffeomorphism
    (F : OpenPartialHomeomorph (X n) (X n))
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hFi : ContDiffOn ℝ ∞ F.symm F.target)
    (O : Set (X n)) (hO : IsOpen O) (hOb : Bornology.IsBounded O)
    (hClO : closure O⊆F.source) :
    ∃ L : OpenPartialHomeomorph (X n) (X n),
      L.source=O ∧ L.target=F '' O ∧
      closure L.source⊆F.source ∧ closure L.target⊆F.target ∧
      Bornology.IsBounded L.source ∧ Bornology.IsBounded L.target ∧
      ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ L.symm ∧
      EqOn L F L.source ∧ EqOn L.symm F.symm L.target := by
  obtain ⟨E,hKE,hES,hET,hClS,hClT,hSb,hTb,hEInf,hEiInf,hEF,hEiF⟩ :=
    exists_actual_bounded_global_smooth_local_diffeomorphism
      F hF hFi (closure O) hOb.isCompact_closure hClO
  have hOE : O⊆E.source := fun x hx => hKE (subset_closure hx)
  have hTargetOpen : IsOpen (E '' O) :=
    (E.isOpen_image_iff_of_subset_source hOE).mpr hO
  let L : OpenPartialHomeomorph (X n) (X n) :=
    { toFun := E
      invFun := E.symm
      source := O
      target := E '' O
      map_source' := fun x hx => mem_image_of_mem E hx
      map_target' := by
        rintro y ⟨x,hx,rfl⟩
        rw [E.left_inv (hOE hx)]
        exact hx
      left_inv' := fun x hx => E.left_inv (hOE hx)
      right_inv' := by
        rintro y ⟨x,hx,rfl⟩
        rw [E.left_inv (hOE hx)]
      continuousOn_toFun := hEInf.continuous.continuousOn
      continuousOn_invFun := hEiInf.continuous.continuousOn
      open_source := hO
      open_target := hTargetOpen }
  have hImage : E '' O=F '' O := by
    apply image_congr
    exact hEF.mono hOE
  have hImageE : E '' O⊆E.target := by
    rintro y ⟨x,hx,rfl⟩
    exact E.map_source (hOE hx)
  exact ⟨L,rfl,hImage,hClO,(closure_mono hImageE).trans hClT,
    hOb,hTb.subset hImageE,hEInf,hEiInf,hEF.mono hOE,hEiF.mono hImageE⟩

theorem exists_actual_whole_subdomain_H1_metric_equiv
    [NeZero n]
    (F : OpenPartialHomeomorph (X n) (X n))
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hFi : ContDiffOn ℝ ∞ F.symm F.target)
    (O : Set (X n)) (hO : IsOpen O) (hOb : Bornology.IsBounded O)
    (hClO : closure O⊆F.source) :
    ∃ (L : OpenPartialHomeomorph (X n) (X n))
      (T : WkpSpaceOn n 1 2 L.target ≃L[ℝ] WkpSpaceOn n 1 2 L.source),
      L.source=O ∧ L.target=F '' O ∧
      closure L.source⊆F.source ∧ closure L.target⊆F.target ∧
      Bornology.IsBounded L.source ∧ Bornology.IsBounded L.target ∧
      ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ L.symm ∧
      EqOn L F L.source ∧ EqOn L.symm F.symm L.target ∧
      (∀ u : WkpSpaceOn n 1 2 L.target,
        ((wkpBaseCoordinateCLM (T u) : X n→ℝ) =ᵐ[domainMeasure n L.source]
          fun x => wkpBaseCoordinateCLM u (F x)) ∧
        ((fun x => wkpGradientCLM (T u) x) =ᵐ[domainMeasure n L.source]
          fun x => WithLp.toLp 2 ((coordinateJacobian F x)ᵀ *ᵥ
            (fun j => wkpGradientCLM u (F x) j)))) ∧
      ∀ (g : MetricField n) (u v : WkpSpaceOn n 1 2 L.target),
        (IntegrableOn (physicalH1MetricDirichletDensity g u v) L.target ↔
          IntegrableOn (physicalH1MetricDirichletDensity (pullbackMetric g F)
            (T u) (T v)) L.source) ∧
        (∫ x in L.source,physicalH1MetricDirichletDensity (pullbackMetric g F)
          (T u) (T v) x) =
          ∫ y in L.target,physicalH1MetricDirichletDensity g u v y := by
  obtain ⟨L,hLS,hLT,hClS,hClT,hSb,hTb,hLInf,hLiInf,hLF,hLiF⟩ :=
    exists_actual_global_smooth_local_subdomain_diffeomorphism F hF hFi O hO hOb hClO
  have hL : ContDiff ℝ 1 L := hLInf.of_le (by simp)
  have hLi : ContDiff ℝ 1 L.symm := hLiInf.of_le (by simp)
  obtain ⟨T,hT,hTi⟩ := exists_actual_bounded_H1_pullback_equiv hL hLi hSb hTb
  have hApply (u : WkpSpaceOn n 1 2 L.target) :
      T u=boundedW1pPullbackCLM hL hLi hTb u :=
    congrFun hT u
  have hD (x : X n) (hx : x∈L.source) : fderiv ℝ L x=fderiv ℝ F x := by
    have he : (L : X n→X n)=ᶠ[𝓝 x]F := by
      filter_upwards [L.open_source.mem_nhds hx] with y hy
      exact hLF hy
    exact he.fderiv_eq
  refine ⟨L,T,hLS,hLT,hClS,hClT,hSb,hTb,hLInf,hLiInf,hLF,hLiF,?_,?_⟩
  · intro u
    rw [hApply]
    constructor
    · filter_upwards [boundedW1pPullbackCLM_base_ae hL hLi hTb u,
        ae_restrict_mem L.open_source.measurableSet] with x hb hx
      change baseRepresentative (boundedW1pPullbackCLM hL hLi hTb u) x=
        baseRepresentative u (F x)
      exact hb.trans (congrArg (baseRepresentative u) (hLF hx))
    · filter_upwards [actual_bounded_H1_pullback_gradient_ae hL hLi hTb u,
        ae_restrict_mem L.open_source.measurableSet] with x hg hx
      rw [hg]
      simp only [coordinateJacobian,hD x hx,hLF hx]
  · intro g u v
    rw [hApply,hApply]
    have hMetric : EqOn (pullbackMetric g L) (pullbackMetric g F) L.source := by
      intro x hx
      simp only [pullbackMetric,coordinateJacobian,hD x hx,hLF hx]
    have hDensity :
        physicalH1MetricDirichletDensity (pullbackMetric g F)
          (boundedW1pPullbackCLM hL hLi hTb u)
          (boundedW1pPullbackCLM hL hLi hTb v) =ᵐ[domainMeasure n L.source]
        physicalH1MetricDirichletDensity (pullbackMetric g L)
          (boundedW1pPullbackCLM hL hLi hTb u)
          (boundedW1pPullbackCLM hL hLi hTb v) := by
      filter_upwards [ae_restrict_mem L.open_source.measurableSet] with x hx
      unfold physicalH1MetricDirichletDensity divergenceCoeff chartVolume
      rw [←hMetric hx]
    exact ⟨(actual_H1_metric_energy_integrableOn_local_pullback hL hLi hTb g u v).trans
      (integrable_congr hDensity.symm),(integral_congr_ae hDensity).trans
        (actual_H1_metric_energy_integral_local_pullback hL hLi hTb g u v)⟩

end WeightedCalderon.GreenSource
