module
public import PhysicalH1PullbackInverse
public import PhysicalH1ClosedCoreTransport
public import SourceExtension
public import PDE.Spaces.Sobolev.Variational.Spaces.ZeroBoundaryCoordinates
import Mathlib.Tactic
/-! A genuine bounded smooth physical pullback preserves the ACTUAL
closure-defined H01 class. Compactly supported smooth tests are
pulled back using a constructed source cutoff, and closedness plus
the actual bounded H1 pullback passes to EVERY H01 state. No
boundary trace, boundary Jacobian or desired test-density premise.
Codex AI; attributed PDEAtlas supported
smooth closure, bounded graph pullback and Mathlib compactness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables MeasureTheory Set Filter
open scoped Sobolev ENNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {E : OpenPartialHomeomorph (X n) (X n)}

theorem exists_actual_smooth_test_of_physical_pullback
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (φ : TestFunctionOn n E.target) :
    ∃ ψ : TestFunctionOn n E.source,
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp))
        hTarget (testFunctionToH1 φ)=testFunctionToH1 ψ := by
  let K : Set (X n) := E.symm '' tsupport φ.1.toFun
  have hK : IsCompact K := φ.1.hasCompactSupport.image hEi.continuous
  have hKS : K⊆E.source := by
    rintro x ⟨y,hy,rfl⟩
    exact E.map_target (φ.2 hy)
  obtain ⟨χ,V,hχ,hχc,hχS,hV,hKV,hVS,hχOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact K E.source hK E.open_source hKS
  let f : X n→ℝ := fun x => χ x*φ.1.toFun (E x)
  have hf : ContDiff ℝ ∞ f := hχ.mul (φ.1.contDiff.comp hE)
  have hfc : HasCompactSupport f := hχc.mul_right
  have hfS : tsupport f⊆E.source := tsupport_mul_subset_left.trans hχS
  let ψ : TestFunctionOn n E.source :=
    ⟨⟨f,hf,hfc,subset_univ _⟩,hfS⟩
  have hfEq : EqOn f (fun x => φ.1.toFun (E x)) E.source := by
    intro x hx
    change χ x*φ.1.toFun (E x)=φ.1.toFun (E x)
    by_cases h : φ.1.toFun (E x)=0
    · simp only [h,mul_zero]
    · have hxK : x∈K :=
        ⟨E x,subset_tsupport φ.1.toFun h,E.left_inv hx⟩
      rw [hχOne (hKV hxK),one_mul]
  let h1 : ContDiff ℝ 1 E := hE.of_le (by simp)
  let hi1 : ContDiff ℝ 1 E.symm := hEi.of_le (by simp)
  have hComp := (quasiMeasurePreserving_partialHomeomorph h1 hi1).ae_eq_comp
    (baseCoordCLM_testFunction_apply_ae φ)
  refine ⟨ψ,?_⟩
  apply WkpSpaceOn.ext_of_base_ae E.open_source
  filter_upwards [boundedW1pPullbackCLM_base_ae h1 hi1 hTarget
      (testFunctionToH1 φ),hComp,
    baseCoordCLM_testFunction_apply_ae ψ,
    ae_restrict_mem E.open_source.measurableSet] with x hP hφ hψ hx
  exact hP.trans (hφ.trans ((hfEq hx).symm.trans hψ.symm))

theorem actual_bounded_H1_pullback_mem_H10
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (u : H10SpaceOn n E.target) :
    boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp))
      hTarget (u : H1SpaceOn n E.target)∈
        (h10SubmoduleOn (n := n) (Ω := E.source)).toSubmodule := by
  apply actual_H1_CLM_preserves_H10_of_tests
    (boundedW1pPullbackCLM (p := (2 : ENNReal))
      (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget) ?_ u
  intro φ
  obtain ⟨ψ,hψ⟩ := exists_actual_smooth_test_of_physical_pullback hE hEi hTarget φ
  exact hψ.symm ▸ testFunctionToH1_mem_H10 ψ

end WeightedCalderon.GreenSource
