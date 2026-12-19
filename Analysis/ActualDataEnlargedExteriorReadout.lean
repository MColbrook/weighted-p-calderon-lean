module
public import PhysicalEnlargedExteriorReadout
public import ActualSourceDataExteriorReadout
public import ActualSourceSingularExteriorReadout

/-! ACTUAL intrinsic DATA equality compares the exterior WHOLE H1 graphs
of the EXACT enlarged H01 sources Q built from each actual M/L/G. This
is the measured source used by the genuine weak-interface and collar
residual/kernel factories. Every measurable exterior subregion and every
rough L2 load is allowed. No exterior response equality is supplied. The
true exterior graph properties of G are supplied by the separately proved
source-only gluing factories. No interior source equality or isometry is
inferred. Codex AI; actual DATA reduction, canonical
full-pair load compatibility and exact graph restriction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.SingularSource
open WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local instance : NeZero (m+1) := ⟨by omega⟩

theorem actual_superquadratic_data_enlarged_source_exterior_eq
    (D Dhat : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hData : actualSuperquadraticDataForm D hp γ₁ a₁ hγ₁ ha₁ =
      actualSuperquadraticDataForm D hp γ₂ a₂ hγ₂ ha₂)
    (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1))) ∪ frontier (Dhat.carrier : Set (Space (m+1))))
    (aNative : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) aNative)) :
    let S := frontier (Dhat.carrier : Set (Space (m+1)))
    let M1 := actualSuperquadraticInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
    let M2 := actualSuperquadraticInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
    let L1 := actualSuperquadraticExteriorInteriorLift D hp γ₁ a₁ hγ₁ ha₁ O S
    let L2 := actualSuperquadraticExteriorInteriorLift D hp γ₂ a₂ hγ₂ ha₂ O S
    let hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
      rw [hFront]; exact subset_union_right
    let hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
      rw [hExterior]; exact sdiff_subset
    ∀ (G1 : (partialDirichletH1 O S) × M1.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (G2 : (partialDirichletH1 O S) × M2.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he1 : ∀ u z,restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))) (G1 (u,z))=u.val)
      (he2 : ∀ u z,restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))) (G2 (u,z))=u.val),
      let Q1 := exteriorEnlargedH10Source Dhat O hΓhatO aNative hB M1.toSubmodule L1 G1 he1
      let Q2 := exteriorEnlargedH10Source Dhat O hΓhatO aNative hB M2.toSubmodule L2 G2 he2
      ∀ (J : Set (Space (m+1))) (hJ : MeasurableSet J),J⊆O →
        ∀ F : DerivLp (m+1) 2 J,
          restrictCLM O.isOpen.measurableSet hODhat
            (Q1 (sourceExtension (Dhat.carrier : Set (Space (m+1))) J hJ F)).val =
          restrictCLM O.isOpen.measurableSet hODhat
            (Q2 (sourceExtension (Dhat.carrier : Set (Space (m+1))) J hJ F)).val := by
  dsimp only
  intro G1 G2 he1 he2 J hJ hJO F
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let M1 := actualSuperquadraticInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
  let M2 := actualSuperquadraticInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
  let L1 := actualSuperquadraticExteriorInteriorLift D hp γ₁ a₁ hγ₁ ha₁ O S
  let L2 := actualSuperquadraticExteriorInteriorLift D hp γ₂ a₂ hγ₂ ha₂ O S
  have hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_right
  have hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior]; exact sdiff_subset
  have hr1 := exteriorEnlargedH10Source_on_supported_exterior Dhat O hΓhatO hODhat
    aNative hB M1.toSubmodule L1 G1 he1 J hJ hJO F
  have hr2 := exteriorEnlargedH10Source_on_supported_exterior Dhat O hΓhatO hODhat
    aNative hB M2.toSubmodule L2 G2 he2 J hJ hJO F
  have hσ := actual_superquadratic_data_exterior_matrix_source_eq D hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hData
    O S aNative hB (sourceExtension (O : Set (Space (m+1))) J hJ F)
  exact hr1.trans ((congrArg (fun u => u.val) hσ).trans hr2.symm)


theorem actual_singular_data_enlarged_source_exterior_eq
    (D Dhat : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (hData : actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ =
      actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1))) ∪ frontier (Dhat.carrier : Set (Space (m+1))))
    (aNative : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) aNative)) :
    let S := frontier (Dhat.carrier : Set (Space (m+1)))
    let M1 := actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
    let M2 := actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
    let L1 := actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ O S
    let L2 := actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ O S
    let hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
      rw [hFront]; exact subset_union_right
    let hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
      rw [hExterior]; exact sdiff_subset
    ∀ (G1 : (partialDirichletH1 O S) × M1.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (G2 : (partialDirichletH1 O S) × M2.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he1 : ∀ u z,restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))) (G1 (u,z))=u.val)
      (he2 : ∀ u z,restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))) (G2 (u,z))=u.val),
      let Q1 := exteriorEnlargedH10Source Dhat O hΓhatO aNative hB M1.toSubmodule L1 G1 he1
      let Q2 := exteriorEnlargedH10Source Dhat O hΓhatO aNative hB M2.toSubmodule L2 G2 he2
      ∀ (J : Set (Space (m+1))) (hJ : MeasurableSet J),J⊆O →
        ∀ F : DerivLp (m+1) 2 J,
          restrictCLM O.isOpen.measurableSet hODhat
            (Q1 (sourceExtension (Dhat.carrier : Set (Space (m+1))) J hJ F)).val =
          restrictCLM O.isOpen.measurableSet hODhat
            (Q2 (sourceExtension (Dhat.carrier : Set (Space (m+1))) J hJ F)).val := by
  dsimp only
  intro G1 G2 he1 he2 J hJ hJO F
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let M1 := actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
  let M2 := actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
  let L1 := actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ O S
  let L2 := actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ O S
  have hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_right
  have hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior]; exact sdiff_subset
  have hr1 := exteriorEnlargedH10Source_on_supported_exterior Dhat O hΓhatO hODhat
    aNative hB M1.toSubmodule L1 G1 he1 J hJ hJO F
  have hr2 := exteriorEnlargedH10Source_on_supported_exterior Dhat O hΓhatO hODhat
    aNative hB M2.toSubmodule L2 G2 he2 J hJ hJO F
  have hσ := actual_singular_data_exterior_matrix_source_eq D hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hData
    O S aNative hB (sourceExtension (O : Set (Space (m+1))) J hJ F)
  exact hr1.trans ((congrArg (fun u => u.val) hσ).trans hr2.symm)


end WeightedCalderon.PhysicalExterior
