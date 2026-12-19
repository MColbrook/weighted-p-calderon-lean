module
public import PhysicalEnlargedH10Source
public import PhysicalCoupledGraphSourceCoherence
/-! Coherence of genuine enlarged H01 sources on supported graph rooms.
The same actual B/M/L energy is used. Supported forcing first identifies both
coordinates of the source state; functorial graph restriction then identifies
the actual H01 potentials on the common room. Global cutoff extensions may
differ elsewhere. Codex AI; true zero-trace codomain
restriction and actual supported-load uniqueness are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem exteriorEnlargedH10Source_eq_on_supported_graph_room
    (Dhat : SmoothBoundedDomain (m+1)) (O W : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
    (hW : (W : Set (Space (m+1)))⊆Dhat.carrier)
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE))
    (M : Submodule ℝ Y) [CompleteSpace M]
    (L : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))→L[ℝ] Y)
    (G1 G2 : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))×M)→L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG1 : ∀ u z,restrictCLM O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))) (G1 (u,z))=u.val)
    (hG2 : ∀ u z,restrictCLM O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))) (G2 (u,z))=u.val)
    (hGraph : ∀ t,
      restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (Space (m+1)))) (G1 t)=
        restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (Space (m+1)))) (G2 t))
    (F : DerivLp (m+1) 2 (W : Set (Space (m+1)))) :
    let FD := sourceExtension (Dhat.carrier : Set (Space (m+1)))
      (W : Set (Space (m+1))) W.isOpen.measurableSet F
    restrictCLM W.isOpen.measurableSet hW
      (exteriorEnlargedH10Source Dhat O hΓO bE hB M L G1 hG1 FD).val =
        restrictCLM W.isOpen.measurableSet hW
          (exteriorEnlargedH10Source Dhat O hΓO bE hB M L G2 hG2 FD).val := by
  dsimp only
  let FD := sourceExtension (Dhat.carrier : Set (Space (m+1)))
    (W : Set (Space (m+1))) W.isOpen.measurableSet F
  have hState :
      exteriorFullWindowSource O Dhat.carrier
          (frontier (Dhat.carrier : Set (Space (m+1)))) bE hB M L G1 FD =
        exteriorFullWindowSource O Dhat.carrier
          (frontier (Dhat.carrier : Set (Space (m+1)))) bE hB M L G2 FD := by
    simpa only [exteriorFullWindowSource] using
      (fullPairObservedSource_eq_of_supported_graph_room
        (m := m)
        (X := partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))))
        (Y := Y) Dhat.carrier W hW
        (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)
        M L hB G1 G2
        (fun t : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))×M =>
          hGraph t) F)
  have hCompose (U : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1)))) :
      restrictCLM W.isOpen.measurableSet hW
          (restrictCLM Dhat.carrier.isOpen.measurableSet
            (subset_univ (Dhat.carrier : Set (Space (m+1)))) U) =
        restrictCLM W.isOpen.measurableSet
          (subset_univ (W : Set (Space (m+1)))) U := by
    exact congrArg
      (fun T : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))) →L[ℝ]
        HkSpaceOn (m+1) 1 (W : Set (Space (m+1))) => T U)
      (restrictCLM_comp W.isOpen.measurableSet Dhat.carrier.isOpen.measurableSet
        hW (subset_univ (Dhat.carrier : Set (Space (m+1)))))
  have hPotential
      (G : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))×M)→L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1)))) :
      restrictCLM W.isOpen.measurableSet hW
        (exteriorFullWindowPotential O Dhat.carrier
          (frontier (Dhat.carrier : Set (Space (m+1)))) bE hB M L G FD) =
      restrictCLM W.isOpen.measurableSet
        (subset_univ (W : Set (Space (m+1))))
        (G (exteriorFullWindowSource O Dhat.carrier
          (frontier (Dhat.carrier : Set (Space (m+1)))) bE hB M L G FD)) := by
    simpa only [exteriorFullWindowPotential,coupledWindowH1Readout,
      ContinuousLinearMap.comp_apply] using
      hCompose (G (exteriorFullWindowSource O Dhat.carrier
        (frontier (Dhat.carrier : Set (Space (m+1)))) bE hB M L G FD))
  have hQ1 := congrArg
    (fun U : HkSpaceOn (m+1) 1 (Dhat.carrier : Set (Space (m+1))) =>
      restrictCLM W.isOpen.measurableSet hW U)
    (exteriorEnlargedH10Source_coe Dhat O hΓO bE hB M L G1 hG1 FD)
  have hQ2 := congrArg
    (fun U : HkSpaceOn (m+1) 1 (Dhat.carrier : Set (Space (m+1))) =>
      restrictCLM W.isOpen.measurableSet hW U)
    (exteriorEnlargedH10Source_coe Dhat O hΓO bE hB M L G2 hG2 FD)
  exact hQ1.trans ((hPotential G1).trans
    ((hGraph (exteriorFullWindowSource O Dhat.carrier
      (frontier (Dhat.carrier : Set (Space (m+1)))) bE hB M L G1 FD)).trans
      ((congrArg
        (fun t : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))×M =>
          restrictCLM W.isOpen.measurableSet
            (subset_univ (W : Set (Space (m+1)))) (G2 t)) hState).trans
          ((hPotential G2).symm.trans hQ2.symm))))

end WeightedCalderon.PhysicalExterior
