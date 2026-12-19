module
public import PhysicalEnlargedH10Source
/-! Exact base-coordinate algebra for the SAME enlarged H01 source.
This is the actual global full-pair inverse observed through the stored H1
gluing; it does not replace that inverse by an interior Dirichlet inverse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ExteriorHilbert
open Set MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem exteriorEnlargedH10Source_base_eq_full_pair_observation
    (Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
    (C : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) C))
    (M : Submodule ℝ Y) [CompleteSpace M]
    (L : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))→L[ℝ]Y)
    (G : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))×M)→L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG : ∀ u z,restrictCLM O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val)
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1)))) :
    wkpBaseCoordinateCLM
      (exteriorEnlargedH10Source Dhat O hΓO C hB M L G hG F).val=
    coupledWindowBaseReadout Dhat.carrier G
      (fullEnergyPairSource
        (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) C)
        M L hB ((innerSL ℝ F).comp (coupledWindowBaseReadout Dhat.carrier G))) := by
  rfl
end WeightedCalderon.PhysicalExterior
