module
public import PhysicalH1PullbackInverse
public import SharedPhysicalBoundaryTrace
public import SourceExtension
import Mathlib.Tactic
/-! A genuine physical H1 pullback fixing the common physical inner
frontier preserves the ACTUAL fractional trace on that frontier.
The proof uses true global smooth density and actual classical
surface traces; no boundary pullback or trace certificate is supplied.
Codex AI; attributed PDEAtlas density/trace,
actual project physical fractional trace injectivity and cutoffs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open MeasureTheory Set Filter TopologicalSpace
open scoped Sobolev ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]

private theorem global_test_domain_base_ae
    (Ω : Set (X (m+1))) [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω]
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    baseRepresentative (globalTestFunctionToDomainW1pLinear
      (Ω := Ω) (2 : ENNReal) φ) =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] φ.1.toFun := by
  simpa only [globalTestFunctionToDomainW1pLinear_eq_mk,baseRepresentative,
    baseIndex_toList,PDE.iteratedPartialDeriv] using
    mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := (2 : ENNReal)) (Ω := Ω)
      φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport (baseIndex (m+1) 1)

theorem innerSurfaceTrace_globalTest_ae
    (D : SmoothBoundedDomain (m+1)) (O : Opens (X (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1)))]
    (hΓO : frontier (D.carrier : Set (X (m+1)))⊆frontier (O : Set (X (m+1))))
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    innerSurfaceTrace D O hΓO
      (globalTestFunctionToDomainW1pLinear
        (Ω := (O : Set (X (m+1)))) (2 : ENNReal) φ)
      =ᵐ[surfaceMeasure (D.carrier : Set (X (m+1)))] φ.1.toFun := by
  unfold innerSurfaceTrace
  simp only [ContinuousLinearMap.comp_apply]
  rw [trace_classical]
  exact (Lp.restrictionCLMOfLE_apply_ae
      (surfaceMeasure_le_of_frontier_subset D O hΓO) _).trans
    (ae_mono (surfaceMeasure_le_of_frontier_subset D O hΓO)
      (globalTestFunctionBoundaryLpLinear_apply_ae
        (Ω := (O : Set (X (m+1)))) (2 : ENNReal) φ))

theorem actual_H1_pullback_inner_surface_trace
    (D : SmoothBoundedDomain (m+1))
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hΓS : frontier (D.carrier : Set (X (m+1)))⊆frontier E.source)
    (hΓT : frontier (D.carrier : Set (X (m+1)))⊆frontier E.target)
    (hFix : EqOn E id (frontier (D.carrier : Set (X (m+1)))))
    (u : H1SpaceOn (m+1) E.target) :
    innerSurfaceTrace D ⟨E.source,E.open_source⟩ hΓS
      (boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget u)=
    innerSurfaceTrace D ⟨E.target,E.open_target⟩ hΓT u := by
  let Ω₁ : Opens (X (m+1)) := ⟨E.source,E.open_source⟩
  let Ω₂ : Opens (X (m+1)) := ⟨E.target,E.open_target⟩
  let h1 : ContDiff ℝ 1 E := hE.of_le (by simp)
  let hi1 : ContDiff ℝ 1 E.symm := hEi.of_le (by simp)
  let P := boundedW1pPullbackCLM (p := (2 : ENNReal)) h1 hi1 hTarget
  have hSb := isBounded_source_of_isBounded_target hEi.continuous hTarget
  obtain ⟨χ,V,hχ,hχc,_hχU,_hV,hClV,_hVU,hχOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact (closure E.source) univ
      hSb.isCompact_closure isOpen_univ (subset_univ _)
  have hClass (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
      innerSurfaceTrace D Ω₁ hΓS
        (P (globalTestFunctionToDomainW1pLinear
          (Ω := E.target) (2 : ENNReal) φ))=
      innerSurfaceTrace D Ω₂ hΓT
        (globalTestFunctionToDomainW1pLinear
          (Ω := E.target) (2 : ENNReal) φ) := by
    let f : X (m+1)→ℝ := fun x => χ x*φ.1.toFun (E x)
    let ψ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m :=
      ⟨⟨f,hχ.mul (φ.1.contDiff.comp hE),hχc.mul_right,subset_univ _⟩,subset_univ _⟩
    have hPull : P (globalTestFunctionToDomainW1pLinear
        (Ω := E.target) (2 : ENNReal) φ)=
        globalTestFunctionToDomainW1pLinear (Ω := E.source) (2 : ENNReal) ψ := by
      apply WkpSpaceOn.ext_of_base_ae E.open_source
      have hc := (quasiMeasurePreserving_partialHomeomorph h1 hi1).ae_eq_comp
        (global_test_domain_base_ae E.target φ)
      filter_upwards [boundedW1pPullbackCLM_base_ae h1 hi1 hTarget
          (globalTestFunctionToDomainW1pLinear (Ω := E.target) (2 : ENNReal) φ),
        hc,global_test_domain_base_ae E.source ψ,
        ae_restrict_mem E.open_source.measurableSet] with x hp hc hψ hx
      refine (hp.trans hc).trans (Eq.trans ?_ hψ.symm)
      change φ.1.toFun (E x)=χ x*φ.1.toFun (E x)
      rw [hχOne (hClV (subset_closure hx)),one_mul]
    rw [hPull]
    apply Lp.ext
    have hΓ : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (X (m+1))),
        x∈frontier (D.carrier : Set (X (m+1))) :=
      ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [innerSurfaceTrace_globalTest_ae D Ω₁ hΓS ψ,
      innerSurfaceTrace_globalTest_ae D Ω₂ hΓT φ,hΓ] with x hs ht hx
    refine hs.trans (Eq.trans ?_ ht.symm)
    change χ x*φ.1.toFun (E x)=φ.1.toFun x
    rw [hχOne (hClV (frontier_subset_closure (hΓS hx))),hFix hx,one_mul]
    rfl
  let L := (innerSurfaceTrace D Ω₁ hΓS).comp P
  let R := innerSurfaceTrace D Ω₂ hΓT
  have hall : (L : H1SpaceOn (m+1) E.target→_)=R :=
    (denseRange_globalTestFunctionToDomainW1pLinear
      (Ω := E.target) (2 : ENNReal) (by norm_num)).equalizer
        L.continuous R.continuous (by funext φ; exact hClass φ)
  exact congrFun hall u

theorem actual_H1_pullback_inner_fractional_trace
    (D : SmoothBoundedDomain (m+1))
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hΓS : frontier (D.carrier : Set (X (m+1)))⊆frontier E.source)
    (hΓT : frontier (D.carrier : Set (X (m+1)))⊆frontier E.target)
    (hFix : EqOn E id (frontier (D.carrier : Set (X (m+1)))))
    (u : H1SpaceOn (m+1) E.target) :
    innerFractionalTrace D ⟨E.source,E.open_source⟩
      (boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget u)=
    innerFractionalTrace D ⟨E.target,E.open_target⟩ u := by
  apply physicalBoundaryValueTwo_injective D
  rw [physicalValue_innerFractionalTrace D _ hΓS,
    physicalValue_innerFractionalTrace D _ hΓT]
  exact actual_H1_pullback_inner_surface_trace D E hE hEi hTarget hΓS hΓT hFix u

end WeightedCalderon.GreenSource
