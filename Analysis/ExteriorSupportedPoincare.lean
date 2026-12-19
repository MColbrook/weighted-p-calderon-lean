module
public import ExteriorWeakGradientKernel
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.Compactness
import Mathlib.Tactic

/-! The actual supported exterior H1 norm is controlled by its REAL weak gradient.
This reuses the pinned PDEAtlas compact-coercivity theorem and genuine C1-domain
Rellich theorem. For the true normal room the zero-gradient kernel is already
derived by actual same-fibre escape; no Poincare or spectral-gap certificate is
assumed. A genuine C1 atlas is explicit here and is constructed by the source
normal-interval factory in the physical application.
Codex AI; PDEAtlas Team Apache-2.0 proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ENNReal Sobolev NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem supportedH1_poincare_of_gradient_kernel
    (A O : Set (ℝ^n)) [Fact (0<n)] [SobolevSpace.Boundary.C1ExtensionAtlas n A]
    (hKernel : ∀ u : supportedH1 A O,wkpGradientCLM (u : HkSpaceOn n 1 A)=0 → u=0) :
    ∃ C : ℝ,0<C ∧ ∀ u : supportedH1 A O,
      ‖u‖≤C*‖wkpGradientCLM (u : HkSpaceOn n 1 A)‖ := by
  let S := supportedH1 A O
  let J : S →L[ℝ] DerivLp n 2 A :=
    wkpBaseCoordinateCLM.comp S.subtypeL
  let G : S →L[ℝ] Lp (ℝ^n) 2 (domainMeasure n A) :=
    wkpGradientCLM.comp S.subtypeL
  have hJ : IsCompactOperator J :=
    SobolevSpace.GraphSpace.Rellich.baseCoordinateL2_isCompactOperator_of_c1Domain.comp_clm
      S.subtypeL
  have hG : Function.Injective G := by
    intro u v huv
    have hz : wkpGradientCLM ((u-v : S) : HkSpaceOn n 1 A)=0 := by
      change G (u-v)=0
      rw [map_sub,huv,sub_self]
    exact sub_eq_zero.mp (hKernel (u-v) hz)
  have hBound (u : S) : ‖u‖≤‖J u‖+(n : ℝ≥0)*‖G u‖ := by
    simpa only [J,G,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
      Submodule.norm_coe,NNReal.coe_natCast] using
        norm_le_base_add_gradient (u : HkSpaceOn n 1 A)
  obtain ⟨C,hC,hEst⟩ := hJ.exists_norm_le_of_injective G (n : ℝ≥0) hBound hG
  exact ⟨C,hC,hEst⟩

theorem supported_normal_exterior_poincare
    {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [Fact (0<n)]
    (E : Q × ℝ → (ℝ^n)) (δ : ℝ) (hδ : 0<δ)
    (hV : IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : ℝ^n)=E (q : Q × ℝ))
    [SobolevSpace.Boundary.C1ExtensionAtlas n
      (E '' ((univ : Set Q) ×ˢ Ioo (-7*δ/8) 0))] :
    let A := E '' ((univ : Set Q) ×ˢ Ioo (-7*δ/8) 0)
    let O := E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) 0)
    ∃ C : ℝ,0<C ∧ ∀ u : supportedH1 A O,
      ‖u‖≤C*‖wkpGradientCLM (u : HkSpaceOn n 1 A)‖ := by
  apply supportedH1_poincare_of_gradient_kernel
  intro u hu
  exact supported_normal_exterior_gradient_kernel E δ hδ hV H hH u hu

end WeightedCalderon.PhysicalExterior
