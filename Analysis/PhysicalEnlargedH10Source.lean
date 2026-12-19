module
public import CoupledEnlargedZeroTrace
public import PhysicalObservedFullSource
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! A genuine bounded ALL-L2(Dhat) source with values in actual H01(Dhat).
The previously derived zero outer trace is used as a theorem, not an input.
Its H1 graph is exactly the original global coupling restricted to Dhat,
and its physical L2 value map is self-adjoint for symmetric literal form.
Codex AI; actual trace-kernel codomain restriction
and the true Hilbert full-pair source are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable (Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
variable (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
variable (aE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
variable (hB : IsCoercive
  (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) aE))
variable (M : Submodule ℝ Y) [CompleteSpace M]
variable (L : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) →L[ℝ] Y)
variable (G : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))) × M →L[ℝ]
  HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
variable (hG : ∀ u z,restrictCLM O.isOpen.measurableSet
  (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val)

def exteriorEnlargedH10Source :
    DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))) :=
  (coupledEnlargedH10Readout Dhat O hΓO G hG).comp
    (exteriorFullWindowSource O Dhat.carrier
      (frontier (Dhat.carrier : Set (Space (m+1)))) aE hB M L G)

theorem exteriorEnlargedH10Source_coe
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1)))) :
    (exteriorEnlargedH10Source Dhat O hΓO aE hB M L G hG F :
      HkSpaceOn (m+1) 1 (Dhat.carrier : Set (Space (m+1)))) =
      exteriorFullWindowPotential O Dhat.carrier
        (frontier (Dhat.carrier : Set (Space (m+1)))) aE hB M L G F := rfl

theorem exteriorEnlargedH10Source_selfadjoint
    (hBsym : ∀ u v : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))),
      exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) aE u v =
        exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) aE v u)
    (F H : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1)))) :
    ⟪wkpBaseCoordinateCLM
        (exteriorEnlargedH10Source Dhat O hΓO aE hB M L G hG F).val,H⟫_ℝ =
      ⟪F,wkpBaseCoordinateCLM
        (exteriorEnlargedH10Source Dhat O hΓO aE hB M L G hG H).val⟫_ℝ := by
  simp only [exteriorEnlargedH10Source_coe]
  exact exteriorFullWindowPotential_selfadjoint O Dhat.carrier
    (frontier (Dhat.carrier : Set (Space (m+1)))) aE hB M L G hBsym F H

theorem exteriorEnlargedH10Source_gradient_ae
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1)))) :
    let state := exteriorFullWindowSource O Dhat.carrier
      (frontier (Dhat.carrier : Set (Space (m+1)))) aE hB M L G F
    (wkpGradientCLM
      (exteriorEnlargedH10Source Dhat O hΓO aE hB M L G hG F).val :
      Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
        wkpGradientCLM (G state) := by
  exact wkpGradientCLM_restrictCLM_ae Dhat.carrier.isOpen.measurableSet
    (subset_univ (Dhat.carrier : Set (Space (m+1)))) _

end WeightedCalderon.PhysicalExterior
