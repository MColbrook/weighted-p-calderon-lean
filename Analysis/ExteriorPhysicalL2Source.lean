module
public import ExteriorPhysicalMatrixForm
public import ExteriorCommonCoerciveSource

/-! Genuine L2 forcing and full-pair source for the literal exterior matrix
integral on the entire outer-zero-trace H1 class. The forcing is the
actual volume pairing, not an arbitrary certificate. The solved equation
retains EVERY exterior state and interior correction as a test.
This is the variational step; global weak gluing and a Green kernel
representation remain separate. Codex AI; pinned
L2 pairing and the actual checked common-coercive source are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.ExteriorHilbert
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def exteriorBaseCLM
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) :
    partialDirichletH1 O S →L[ℝ] DerivLp (m+1) 2 (O : Set (ℝ^(m+1))) :=
  wkpBaseCoordinateCLM.comp (partialDirichletH1 O S).subtypeL

def exteriorL2Load
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) :
    DerivLp (m+1) 2 (O : Set (ℝ^(m+1))) →L[ℝ] StrongDual ℝ (partialDirichletH1 O S) :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (exteriorBaseCLM O S)

theorem exteriorL2Load_apply
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (σ : DerivLp (m+1) 2 (O : Set (ℝ^(m+1))))
    (u : partialDirichletH1 O S) :
    exteriorL2Load O S σ u = ∫ x,σ x*exteriorBaseCLM O S u x
      ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))) := by
  change inner ℝ σ (exteriorBaseCLM O S u) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [RCLike.inner_apply,mul_comm]

theorem exteriorL2Load_integrable
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (σ : DerivLp (m+1) 2 (O : Set (ℝ^(m+1))))
    (u : partialDirichletH1 O S) :
    Integrable (fun x => σ x*exteriorBaseCLM O S u x)
      (SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1)))) := by
  have h := L2.integrable_inner (𝕜 := ℝ) σ (exteriorBaseCLM O S u)
  apply h.congr
  filter_upwards with x
  simp [RCLike.inner_apply,mul_comm]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def exteriorMatrixSource
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
    (hB : IsCoercive (exteriorMatrixForm O S a))
    (M : Submodule ℝ Y) [CompleteSpace M] (L : partialDirichletH1 O S →L[ℝ] Y) :
    DerivLp (m+1) 2 (O : Set (ℝ^(m+1))) →L[ℝ] (partialDirichletH1 O S × M) :=
  let F : StrongDual ℝ (partialDirichletH1 O S) →L[ℝ] (partialDirichletH1 O S × M) :=
    coerciveExtendedSource (X := partialDirichletH1 O S) (Y := Y)
      (exteriorMatrixForm O S a) M L hB
  F.comp (exteriorL2Load O S)

theorem exteriorMatrixSource_equation
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
    (hB : IsCoercive (exteriorMatrixForm O S a))
    (M : Submodule ℝ Y) [CompleteSpace M] (L : partialDirichletH1 O S →L[ℝ] Y)
    (σ : DerivLp (m+1) 2 (O : Set (ℝ^(m+1))))
    (w : partialDirichletH1 O S) (k : M) :
    let state := exteriorMatrixSource O S a hB M L σ
    exteriorMatrixForm O S a state.1 w+
      ⟪L state.1+(state.2:Y),L w+(k:Y)⟫_ℝ =
      ∫ x,σ x*exteriorBaseCLM O S w x
        ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))) := by
  have h := coerciveExtendedSource_equation (exteriorMatrixForm O S a) M L hB
    (exteriorL2Load O S σ) (w,k)
  rw [coerciveExtendedForm_apply,exteriorL2Load_apply] at h
  simpa only [exteriorMatrixSource,ContinuousLinearMap.comp_apply] using h

theorem exteriorMatrixSource_integral_equation
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1)))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (ℝ^(m+1))))
    (hB : IsCoercive (exteriorMatrixForm O S a))
    (M : Submodule ℝ Y) [CompleteSpace M] (L : partialDirichletH1 O S →L[ℝ] Y)
    (σ : DerivLp (m+1) 2 (O : Set (ℝ^(m+1))))
    (w : partialDirichletH1 O S) (k : M) :
    let state := exteriorMatrixSource O S a hB M L σ
    (∫ x,∑ i,∑ j,a i j x *
      (wkpGradientCLM (state.1 : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
      (wkpGradientCLM (w : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i
        ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))))+
      ⟪L state.1+(state.2:Y),L w+(k:Y)⟫_ℝ =
      ∫ x,σ x*exteriorBaseCLM O S w x
        ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))) := by
  have h := exteriorMatrixSource_equation O S a hB M L σ w k
  dsimp only at h ⊢
  rw [(exteriorMatrixForm_integral O S a _ w).2] at h
  exact h

end WeightedCalderon.PhysicalExterior
