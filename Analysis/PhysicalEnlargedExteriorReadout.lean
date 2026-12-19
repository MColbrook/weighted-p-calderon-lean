module
public import PhysicalEnlargedH10Source
public import PhysicalExteriorLoadCompatibility

/-! The ACTUAL enlarged H01 source retains the measured exterior response.
For every rough load supported in any measurable exterior subregion, its
WHOLE exterior H1 graph is exactly the exterior source actually compared
by DATA. This keeps the canonical full-pair observation, and prevents
replacing the constructed source by an unconstrained local inverse.
Codex AI; exact graph restriction composition,
true full-pair source compatibility and outer H01 realization reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable (Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
variable (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
variable (hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier)
variable (aE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
variable (hB : IsCoercive
  (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) aE))
variable (M : Submodule ℝ Y) [CompleteSpace M]
variable (L : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) →L[ℝ] Y)
variable (G : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))) × M →L[ℝ]
  HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
variable (hG : ∀ u z,restrictCLM O.isOpen.measurableSet
  (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val)

include hODhat in
theorem exteriorEnlargedH10Source_restrict_exterior
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1)))) :
    restrictCLM O.isOpen.measurableSet hODhat
        (exteriorEnlargedH10Source Dhat O hΓO aE hB M L G hG F).val =
      (exteriorFullWindowSource O Dhat.carrier
        (frontier (Dhat.carrier : Set (Space (m+1)))) aE hB M L G F).1.val := by
  let state := exteriorFullWindowSource O Dhat.carrier
    (frontier (Dhat.carrier : Set (Space (m+1)))) aE hB M L G F
  have hc := congrArg
    (fun T : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))) →L[ℝ]
      HkSpaceOn (m+1) 1 (O : Set (Space (m+1))) => T (G state))
    (restrictCLM_comp (n := m+1) (k := 1) (p := (2 : ENNReal))
      O.isOpen.measurableSet Dhat.carrier.isOpen.measurableSet hODhat
      (subset_univ (Dhat.carrier : Set (Space (m+1)))))
  exact hc.trans (hG state.1 state.2)

include hODhat in
theorem exteriorEnlargedH10Source_on_supported_exterior
    (J : Set (Space (m+1))) (hJ : MeasurableSet J) (hJO : J⊆O)
    (F : DerivLp (m+1) 2 J) :
    restrictCLM O.isOpen.measurableSet hODhat
      (exteriorEnlargedH10Source Dhat O hΓO aE hB M L G hG
        (sourceExtension (Dhat.carrier : Set (Space (m+1))) J hJ F)).val =
      (exteriorMatrixSource O (frontier (Dhat.carrier : Set (Space (m+1))))
        aE hB M L (sourceExtension (O : Set (Space (m+1))) J hJ F)).1.val := by
  have hr := exteriorEnlargedH10Source_restrict_exterior Dhat O hΓO hODhat
    aE hB M L G hG (sourceExtension (Dhat.carrier : Set (Space (m+1))) J hJ F)
  have hs := exteriorFullWindowSource_on_supported_exterior O Dhat.carrier
    (frontier (Dhat.carrier : Set (Space (m+1)))) aE hB M L G hG J hJ hJO
    (hJO.trans hODhat) F
  exact hr.trans (congrArg (fun state => state.1.val) hs)

end WeightedCalderon.PhysicalExterior
