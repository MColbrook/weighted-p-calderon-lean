module
public import PairedEnlargedPhysicalSourceReadout
/-! Covariance of the WHOLE exterior H1 readings of two explicit enlarged
H01 sources. The SAME G_i/M_i/L_i and supported loads remain in the
conclusion, even when the enlarged domains and exterior coefficients differ.
This auxiliary composition uses a proved exterior-source covariance and
the actual H1 pullback realization of J; it does not posit a replacement
local inverse or conclude DATA comparison without that separate proof.
Codex AI; exact supported full-pair readings reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable {Y₁ Y₂ : Type*}
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]

theorem actual_paired_enlarged_source_exterior_graph_covariance
    (Dhat₁ : SmoothBoundedDomain (m+1)) (O₁ : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O₁ : Set (Space (m+1)))]
    (hΓ₁ : frontier (Dhat₁.carrier : Set (Space (m+1)))⊆frontier (O₁ : Set (Space (m+1))))
    (hO₁ : (O₁ : Set (Space (m+1)))⊆Dhat₁.carrier)
    (b₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O₁ : Set (Space (m+1))))
    (hB₁ : IsCoercive (exteriorMatrixForm O₁ (frontier (Dhat₁.carrier : Set (Space (m+1)))) b₁))
    (M₁ : Submodule ℝ Y₁) [CompleteSpace M₁]
    (L₁ : partialDirichletH1 O₁ (frontier (Dhat₁.carrier : Set (Space (m+1)))) →L[ℝ] Y₁)
    (G₁ : partialDirichletH1 O₁ (frontier (Dhat₁.carrier : Set (Space (m+1)))) × M₁ →L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG₁ : ∀ u z,restrictCLM O₁.isOpen.measurableSet
      (subset_univ (O₁ : Set (Space (m+1)))) (G₁ (u,z))=u.val)
    (Dhat₂ : SmoothBoundedDomain (m+1)) (O₂ : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O₂ : Set (Space (m+1)))]
    (hΓ₂ : frontier (Dhat₂.carrier : Set (Space (m+1)))⊆frontier (O₂ : Set (Space (m+1))))
    (hO₂ : (O₂ : Set (Space (m+1)))⊆Dhat₂.carrier)
    (b₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O₂ : Set (Space (m+1))))
    (hB₂ : IsCoercive (exteriorMatrixForm O₂ (frontier (Dhat₂.carrier : Set (Space (m+1)))) b₂))
    (M₂ : Submodule ℝ Y₂) [CompleteSpace M₂]
    (L₂ : partialDirichletH1 O₂ (frontier (Dhat₂.carrier : Set (Space (m+1)))) →L[ℝ] Y₂)
    (G₂ : partialDirichletH1 O₂ (frontier (Dhat₂.carrier : Set (Space (m+1)))) × M₂ →L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG₂ : ∀ u z,restrictCLM O₂.isOpen.measurableSet
      (subset_univ (O₂ : Set (Space (m+1)))) (G₂ (u,z))=u.val)
    (J : partialDirichletH1 O₂ (frontier (Dhat₂.carrier : Set (Space (m+1)))) ≃L[ℝ]
      partialDirichletH1 O₁ (frontier (Dhat₁.carrier : Set (Space (m+1)))))
    (P : H1SpaceOn (m+1) (O₂ : Set (Space (m+1))) →L[ℝ]
      H1SpaceOn (m+1) (O₁ : Set (Space (m+1))))
    (hJP : ∀ u,(J u : H1SpaceOn (m+1) (O₁ : Set (Space (m+1))))=P u.val)
    (F₁ : DerivLp (m+1) 2 (O₁ : Set (Space (m+1))))
    (F₂ : DerivLp (m+1) 2 (O₂ : Set (Space (m+1))))
    (hSource : J ((exteriorMatrixSource O₂
        (frontier (Dhat₂.carrier : Set (Space (m+1)))) b₂ hB₂ M₂ L₂ F₂).1)=
      (exteriorMatrixSource O₁
        (frontier (Dhat₁.carrier : Set (Space (m+1)))) b₁ hB₁ M₁ L₁ F₁).1) :
    restrictCLM O₁.isOpen.measurableSet hO₁
      (exteriorEnlargedH10Source Dhat₁ O₁ hΓ₁ b₁ hB₁ M₁ L₁ G₁ hG₁
        (sourceExtension (Dhat₁.carrier : Set (Space (m+1)))
          (O₁ : Set (Space (m+1))) O₁.isOpen.measurableSet F₁)).val =
      P (restrictCLM O₂.isOpen.measurableSet hO₂
        (exteriorEnlargedH10Source Dhat₂ O₂ hΓ₂ b₂ hB₂ M₂ L₂ G₂ hG₂
          (sourceExtension (Dhat₂.carrier : Set (Space (m+1)))
            (O₂ : Set (Space (m+1))) O₂.isOpen.measurableSet F₂)).val) := by
  have hr₁ := actual_enlarged_source_on_whole_exterior
    Dhat₁ O₁ hΓ₁ hO₁ b₁ hB₁ M₁ L₁ G₁ hG₁ F₁
  have hr₂ := actual_enlarged_source_on_whole_exterior
    Dhat₂ O₂ hΓ₂ hO₂ b₂ hB₂ M₂ L₂ G₂ hG₂ F₂
  exact hr₁.trans ((congrArg (fun u => u.val) hSource.symm).trans
    ((hJP _).trans (congrArg P hr₂.symm)))

end WeightedCalderon.PhysicalExterior
