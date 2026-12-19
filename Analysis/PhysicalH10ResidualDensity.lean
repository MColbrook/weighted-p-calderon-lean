module
public import UniformLocalSource
public import PDE.Spaces.Sobolev.Localization.Cutoff.Coordinates

/-! Actual H01 test density extends local compact smooth tested equalities
to every cut-off H01 test. The residual operator subtracts the genuine
unshifted matrix Dirichlet inverse; its L2 value symmetry is derived.
These are algebra/density tools. A physical residual equation is not an
input or conclusion until actual coefficient matching and source laws
are supplied by the next assembly.
Codex AI; pinned actual H01 core density/cutoff
product and attributed genuine matrix Lax--Milgram source are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : Set (Space n)}

theorem cutoffH10_form_eq_of_tests (hΩ : IsOpen Ω)
    (B : H10SpaceOn n Ω →L[ℝ] H10SpaceOn n Ω →L[ℝ] ℝ)
    (u v : H10SpaceOn n Ω) (V : Set (Space n))
    (σ : 𝓓((⊤ : Opens (Space n)),ℝ)) (hσ : tsupport σ.toFun⊆V)
    (hTest : ∀ φ : TestFunctionOn n Ω,tsupport φ.1.toFun⊆V →
      B u (testFunctionToH10 φ)=B v (testFunctionToH10 φ))
    (w : H10SpaceOn n Ω) :
    B u (cutoffH10 hΩ σ w)=B v (cutoffH10 hΩ σ w) := by
  let L := (B u).comp (cutoffH10 hΩ σ)
  let R := (B v).comp (cutoffH10 hΩ σ)
  have hall : (L : H10SpaceOn n Ω → ℝ)=R :=
    denseRange_testFunctionToH10Linear.equalizer L.continuous R.continuous (by
      funext φ
      change B u (cutoffH10 hΩ σ (testFunctionToH10 φ)) =
        B v (cutoffH10 hΩ σ (testFunctionToH10 φ))
      rw [cutoffH10_testFunction]
      exact hTest
        (⟨TestFunction.mul σ φ.1,tsupport_mul_subset_right.trans φ.2⟩ :
          TestFunctionOn n Ω) (tsupport_mul_subset_left.trans hσ))
  exact congrFun hall w

def matchedPhysicalSourceResidual (hn : 0<n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (Q : DerivLp n 2 Ω →L[ℝ] H10SpaceOn n Ω) :
    DerivLp n 2 Ω →L[ℝ] H10SpaceOn n Ω :=
  Q - matrixDirichletSource hn hΩb A hA

theorem matchedPhysicalSourceResidual_selfadjoint
    (hn : 0<n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (hAsym : AESymmetricCoefficient A)
    (Q : DerivLp n 2 Ω →L[ℝ] H10SpaceOn n Ω)
    (hQsym : ∀ F H : DerivLp n 2 Ω,⟪baseCoordCLM (Q F),H⟫_ℝ =
      ⟪F,baseCoordCLM (Q H)⟫_ℝ)
    (F H : DerivLp n 2 Ω) :
    ⟪baseCoordCLM (matchedPhysicalSourceResidual hn hΩb A hA Q F),H⟫_ℝ =
      ⟪F,baseCoordCLM (matchedPhysicalSourceResidual hn hΩb A hA Q H)⟫_ℝ := by
  change ⟪baseCoordCLM (Q F-matrixDirichletSource hn hΩb A hA F),H⟫_ℝ =
    ⟪F,baseCoordCLM (Q H-matrixDirichletSource hn hΩb A hA H)⟫_ℝ
  rw [map_sub,map_sub,inner_sub_left,inner_sub_right,hQsym,
    matrixDirichletSource_value_symmetry hn hΩb A hA hAsym]

end WeightedCalderon.PhysicalExterior
