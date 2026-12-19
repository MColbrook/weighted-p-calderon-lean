module
public import PhysicalEnlargedExteriorReadout
/-! Exact supported-source readings for the SAME genuinely glued enlarged H01
source. The first root removes the redundant self extension. The second
identifies its WHOLE exterior H1 graph with the literal exterior matrix
source for EVERY rough L2 load on the entire exterior. No selected local
inverse replaces this same G/M/L construction.
Codex AI; attributed native zero extension,
full-pair coercive uniqueness and genuine gluing readings reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open SobolevSpace.WeakChangeOfVariables
open scoped Sobolev ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_sourceExtension_self
    {n : ℕ} (Ω : Set (Space n)) (hΩ : MeasurableSet Ω)
    (F : DerivLp n 2 Ω) :
    sourceExtension Ω Ω hΩ F=F := by
  apply Lp.ext
  filter_upwards [sourceExtension_ae Ω Ω hΩ F,ae_restrict_mem hΩ] with x hx hmem
  exact hx.trans (indicator_of_mem hmem _)

theorem actual_enlarged_source_on_whole_exterior
    {m : ℕ} [Fact (0 < m+1)]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
    (hOD : (O : Set (Space (m+1)))⊆Dhat.carrier)
    (aE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) aE))
    (M : Submodule ℝ Y) [CompleteSpace M]
    (L : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) →L[ℝ] Y)
    (G : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) × M →L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG : ∀ u z,restrictCLM O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val)
    (F : DerivLp (m+1) 2 (O : Set (Space (m+1)))) :
    restrictCLM O.isOpen.measurableSet hOD
      (exteriorEnlargedH10Source Dhat O hΓO aE hB M L G hG
        (sourceExtension (Dhat.carrier : Set (Space (m+1)))
          (O : Set (Space (m+1))) O.isOpen.measurableSet F)).val =
      (exteriorMatrixSource O (frontier (Dhat.carrier : Set (Space (m+1))))
        aE hB M L F).1.val := by
  have h := exteriorEnlargedH10Source_on_supported_exterior
    Dhat O hΓO hOD aE hB M L G hG
      (O : Set (Space (m+1))) O.isOpen.measurableSet (subset_refl _) F
  rw [actual_sourceExtension_self] at h
  exact h

end WeightedCalderon.PhysicalExterior
