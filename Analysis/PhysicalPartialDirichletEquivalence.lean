module
public import PhysicalPartialTracePullback
public import PhysicalInnerTracePullback
import Mathlib.Tactic
/-! A genuine continuous linear equivalence of ENTIRE geometric
partial-Dirichlet H1 classes, with free inner traces. Actual face
geometry plus cutoff/H01 transport prove membership in both
directions. Both underlying maps are the actual bounded physical
Sobolev pullbacks; literal metric energy and integrability survive.
Codex AI; attributed PDEAtlas graph, actual
trace kernel and Mathlib continuous equivalence reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open MeasureTheory Set Filter TopologicalSpace
open scoped Sobolev ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [NeZero (m+1)]
variable {E : OpenPartialHomeomorph (X (m+1)) (X (m+1))}

theorem exists_actual_partial_dirichlet_H1_equiv
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hSource : Bornology.IsBounded E.source)
    (hTarget : Bornology.IsBounded E.target)
    (S₁ S₂ : Set (X (m+1))) (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂)
    (hFront₁ : S₁⊆frontier E.source) (hFront₂ : S₂⊆frontier E.target)
    (hMap : MapsTo E S₁ S₂) (hMapInv : MapsTo E.symm S₂ S₁)
    (W₁ W₂ : Set (X (m+1))) (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hS₁W₁ : S₁⊆W₁) (hS₂W₂ : S₂⊆W₂)
    (hFace₁ : frontier E.source∩W₁⊆S₁)
    (hFace₂ : frontier E.target∩W₂⊆S₂) :
    ∃ T : partialDirichletH1 ⟨E.target,E.open_target⟩ S₂ ≃L[ℝ]
          partialDirichletH1 ⟨E.source,E.open_source⟩ S₁,
      (∀ u,(T u : H1SpaceOn (m+1) E.source)=
        boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp))
          hTarget (u : H1SpaceOn (m+1) E.target)) ∧
      (∀ v,(T.symm v : H1SpaceOn (m+1) E.target)=
        boundedW1pPullbackCLM (hEi.of_le (by simp)) (hE.of_le (by simp))
          hSource (v : H1SpaceOn (m+1) E.source)) ∧
      ∀ (g : MetricField (m+1))
        (u v : partialDirichletH1 ⟨E.target,E.open_target⟩ S₂),
        (IntegrableOn (physicalH1MetricDirichletDensity g
          (u : H1SpaceOn (m+1) E.target) (v : H1SpaceOn (m+1) E.target)) E.target ↔
          IntegrableOn (physicalH1MetricDirichletDensity (pullbackMetric g E)
            (T u : H1SpaceOn (m+1) E.source) (T v : H1SpaceOn (m+1) E.source)) E.source) ∧
        (∫ x in E.source,physicalH1MetricDirichletDensity (pullbackMetric g E)
          (T u : H1SpaceOn (m+1) E.source) (T v : H1SpaceOn (m+1) E.source) x)=
        ∫ y in E.target,physicalH1MetricDirichletDensity g
          (u : H1SpaceOn (m+1) E.target) (v : H1SpaceOn (m+1) E.target) y := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.symm.source :=
    (inferInstance : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.symm.target :=
    (inferInstance : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source)
  let Ω₁ : Opens (X (m+1)) := ⟨E.source,E.open_source⟩
  let Ω₂ : Opens (X (m+1)) := ⟨E.target,E.open_target⟩
  let h1 : ContDiff ℝ 1 E := hE.of_le (by simp)
  let hi1 : ContDiff ℝ 1 E.symm := hEi.of_le (by simp)
  let P := boundedW1pPullbackCLM (p := (2 : ENNReal)) h1 hi1 hTarget
  let Q := boundedW1pPullbackCLM (p := (2 : ENNReal)) hi1 h1 hSource
  let P₀ : partialDirichletH1 Ω₂ S₂→L[ℝ]partialDirichletH1 Ω₁ S₁ :=
    (P.comp (partialDirichletH1 Ω₂ S₂).subtypeL).codRestrict
      (partialDirichletH1 Ω₁ S₁)
      (fun u => actual_H1_pullback_preserves_partial_zero_trace
        hE hEi hTarget S₁ S₂ hS₁.measurableSet hS₂ hFront₁ hMap
        W₂ hW₂ hS₂W₂ hFace₂ u)
  let Q₀ : partialDirichletH1 Ω₁ S₁→L[ℝ]partialDirichletH1 Ω₂ S₂ :=
    (Q.comp (partialDirichletH1 Ω₁ S₁).subtypeL).codRestrict
      (partialDirichletH1 Ω₂ S₂)
      (fun v => actual_H1_pullback_preserves_partial_zero_trace (E := E.symm)
        hEi hE hSource S₂ S₁ hS₂.measurableSet hS₁ hFront₂ hMapInv
        W₁ hW₁ hS₁W₁ hFace₁ v)
  let T : partialDirichletH1 Ω₂ S₂ ≃L[ℝ]partialDirichletH1 Ω₁ S₁ :=
    { toFun := P₀
      invFun := Q₀
      map_add' := P₀.map_add
      map_smul' := P₀.map_smul
      left_inv := fun u => Subtype.ext
        (actual_H1_pullback_inverse_left h1 hi1 hSource hTarget u.val)
      right_inv := fun v => Subtype.ext
        (actual_H1_pullback_inverse_right h1 hi1 hSource hTarget v.val)
      continuous_toFun := P₀.continuous
      continuous_invFun := Q₀.continuous }
  refine ⟨T,(fun _ => rfl),(fun _ => rfl),?_⟩
  intro g u v
  exact ⟨actual_H1_metric_energy_integrableOn_local_pullback h1 hi1 hTarget
      g u.val v.val,
    actual_H1_metric_energy_integral_local_pullback h1 hi1 hTarget
      g u.val v.val⟩

end WeightedCalderon.GreenSource
