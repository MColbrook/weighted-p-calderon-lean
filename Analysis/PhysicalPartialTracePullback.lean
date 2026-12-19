module
public import PhysicalH10Pullback
public import PartialDirichletSobolevSpace
import Mathlib.Tactic
/-! Actual partial-zero-trace transport through a bounded physical
diffeomorphism. A constructed cutoff near the compact target face
turns the state into true H01, which the actual pullback preserves.
An actual compact source cutoff and trace multiplication then give
zero trace on the mapped face. No surface pullback/Jacobian or
partial-state density certificate is assumed.
Codex AI; attributed PDEAtlas graph/trace
kernel and the genuine project scalar multiplier/zero-trace proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open MeasureTheory Set Filter TopologicalSpace
open scoped Sobolev ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {E : OpenPartialHomeomorph (X (m+1)) (X (m+1))}

theorem actual_H1_pullback_scalarMultiplier
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (χ κ : X (m+1)→ℝ) (hχ : ContDiff ℝ ∞ χ) (hκ : ContDiff ℝ ∞ κ)
    (hχc : HasCompactSupport χ) (hκc : HasCompactSupport κ)
    (hMatch : EqOn κ (fun x => χ (E x)) E.source)
    (u : H1SpaceOn (m+1) E.target) :
    boundedW1pPullbackCLM hE hEi hTarget
      (compactScalarSobolevMultiplier ⟨E.target,E.open_target⟩ 2 χ hχ hχc u)=
    compactScalarSobolevMultiplier ⟨E.source,E.open_source⟩ 2 κ hκ hκc
      (boundedW1pPullbackCLM hE hEi hTarget u) := by
  let P := boundedW1pPullbackCLM (p := (2 : ENNReal)) hE hEi hTarget
  have hComp := (quasiMeasurePreserving_partialHomeomorph hE hEi).ae_eq_comp
    (compactScalarSobolevMultiplier_base_ae ⟨E.target,E.open_target⟩ 2 χ hχ hχc u)
  apply WkpSpaceOn.ext_of_base_ae E.open_source
  filter_upwards [boundedW1pPullbackCLM_base_ae hE hEi hTarget
      (compactScalarSobolevMultiplier ⟨E.target,E.open_target⟩ 2 χ hχ hχc u),
    hComp,compactScalarSobolevMultiplier_base_ae ⟨E.source,E.open_source⟩
      2 κ hκ hκc (P u),
    boundedW1pPullbackCLM_base_ae hE hEi hTarget u,
    ae_restrict_mem E.open_source.measurableSet] with x hPC hC hKP hP hx
  change baseRepresentative _ x=baseRepresentative _ x
  refine (hPC.trans hC).trans (Eq.trans ?_ hKP.symm)
  exact (congrArg (fun z => χ (E x)*z) hP.symm).trans
    (congrArg (fun z => z*baseRepresentative (P u) x) (hMatch hx).symm)

theorem actual_H1_pullback_preserves_partial_zero_trace
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (S₁ S₂ : Set (X (m+1))) (hS₁ : MeasurableSet S₁)
    (hS₂ : IsCompact S₂) (hS₁Frontier : S₁⊆frontier E.source)
    (hMap : MapsTo E S₁ S₂)
    (W₂ : Set (X (m+1))) (hW₂ : IsOpen W₂) (hS₂W₂ : S₂⊆W₂)
    (hFace : frontier E.target∩W₂⊆S₂)
    (u : partialDirichletH1 ⟨E.target,E.open_target⟩ S₂) :
    boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp))
      hTarget (u : H1SpaceOn (m+1) E.target)∈
        partialDirichletH1 ⟨E.source,E.open_source⟩ S₁ := by
  let Ω₁ : Opens (X (m+1)) := ⟨E.source,E.open_source⟩
  let Ω₂ : Opens (X (m+1)) := ⟨E.target,E.open_target⟩
  let h1 : ContDiff ℝ 1 E := hE.of_le (by simp)
  let hi1 : ContDiff ℝ 1 E.symm := hEi.of_le (by simp)
  let P := boundedW1pPullbackCLM (p := (2 : ENNReal)) h1 hi1 hTarget
  obtain ⟨χ,V,hχ,hχc,hχW,hV,hS₂V,hVW,hχOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact S₂ W₂ hS₂ hW₂ hS₂W₂
  let uχ := compactScalarSobolevMultiplier Ω₂ 2 χ hχ hχc
    (u : H1SpaceOn (m+1) E.target)
  have huχ : uχ∈(h10SubmoduleOn (n := m+1) (Ω := E.target)).toSubmodule :=
    cutoff_partialDirichlet_mem_H10 Ω₂ W₂ S₂ hS₂.measurableSet
      hFace χ hχ hχc hχW u
  have hPuχ := actual_bounded_H1_pullback_mem_H10 hE hEi hTarget ⟨uχ,huχ⟩
  have hSource := isBounded_source_of_isBounded_target hEi.continuous hTarget
  obtain ⟨η,V₁,hη,hηc,_hηU,hV₁,hClV₁,_hV₁U,hηOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact (closure E.source) univ
      hSource.isCompact_closure isOpen_univ (subset_univ _)
  let κ : X (m+1)→ℝ := fun x => η x*χ (E x)
  have hκ : ContDiff ℝ ∞ κ := hη.mul (hχ.comp hE)
  have hκc : HasCompactSupport κ := hηc.mul_right
  have hMatch : EqOn κ (fun x => χ (E x)) E.source := by
    intro x hx
    change η x*χ (E x)=χ (E x)
    rw [hηOne (hClV₁ (subset_closure hx)),one_mul]
  have hκOne : EqOn κ (fun _ => 1) S₁ := by
    intro x hx
    change η x*χ (E x)=1
    rw [hηOne (hClV₁ (frontier_subset_closure (hS₁Frontier hx))),
      hχOne (hS₂V (hMap hx)),one_mul]
  have hMul := actual_H1_pullback_scalarMultiplier h1 hi1 hTarget
    χ κ hχ hκ hχc hκc hMatch (u : H1SpaceOn (m+1) E.target)
  have hZero : trace (m := m) (Ω := E.source)
      (compactScalarSobolevMultiplier Ω₁ 2 κ hκ hκc
        (P (u : H1SpaceOn (m+1) E.target)))=0 := by
    rw [←hMul]
    exact (trace_eq_zero_iff_mem_H10 _).mpr hPuχ
  have hZeroM := (trace_scalarMultiplier Ω₁ κ hκ hκc
    (P (u : H1SpaceOn (m+1) E.target))).symm.trans hZero
  change P (u : H1SpaceOn (m+1) E.target)∈partialDirichletH1 Ω₁ S₁
  apply (mem_partialDirichletH1_iff Ω₁ S₁
    (P (u : H1SpaceOn (m+1) E.target))).mpr
  have hMult := compactMeasureMultiplier_apply_ae (surfaceMeasure E.source)
    κ hκ.continuous hκc (trace (m := m) (Ω := E.source)
      (P (u : H1SpaceOn (m+1) E.target)))
  let τ : Lp ℝ 2 (surfaceMeasure E.source) :=
    trace (m := m) (Ω := E.source) (P (u : H1SpaceOn (m+1) E.target))
  have hM0 : compactMeasureMultiplier (surfaceMeasure E.source)
      κ hκ.continuous hκc τ=0 := hZeroM
  have hMPoint :
      (compactMeasureMultiplier (surfaceMeasure E.source)
        κ hκ.continuous hκc τ : X (m+1)→ℝ)
      =ᵐ[surfaceMeasure E.source]
        (0 : Lp ℝ 2 (surfaceMeasure E.source)) :=
    Filter.Eventually.of_forall (fun x =>
      congrArg (fun w : Lp ℝ 2 (surfaceMeasure E.source) => w x) hM0)
  have hZeroAE :
      (compactMeasureMultiplier (surfaceMeasure E.source)
        κ hκ.continuous hκc τ : X (m+1)→ℝ)
      =ᵐ[surfaceMeasure E.source] fun _ => 0 :=
    hMPoint.trans (Lp.coeFn_zero ℝ 2 (surfaceMeasure E.source))
  have hProductZero := hMult.symm.trans hZeroAE
  filter_upwards [ae_restrict_of_ae hProductZero,
    ae_restrict_mem hS₁] with x hz hx
  change κ x*τ x=0 at hz
  change τ x=0
  rw [hκOne hx,one_mul] at hz
  exact hz

end WeightedCalderon.GreenSource
