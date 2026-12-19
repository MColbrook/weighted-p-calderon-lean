module
public import HalfspaceSuperlevelEnergy

/-! True load bounds requiring a cap only on the actual active superlevel.
The genuine indicator restriction is idempotent and vanishes off that set.
Thus its global AE bound needs only the displayed bound ON that set; the
original unrestricted load may be unbounded elsewhere. The cutoff L2
measure estimate retains only finite cutoff-support measure, not a finite
ambient halfspace. No altered PDE or load-derivative estimate is asserted.
Reuse: actual Lp classes, indicator representatives, finite-set integral
norm and tail support calculus in the checked imports. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem halfspaceSuperlevelLoad_idempotent {m : ℕ} (k : ℝ)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :
    halfspaceSuperlevelLoad k U (halfspaceSuperlevelLoad k U F) = halfspaceSuperlevelLoad k U F := by
  apply Lp.ext
  filter_upwards [halfspaceSuperlevelLoad_ae k U (halfspaceSuperlevelLoad k U F),
    halfspaceSuperlevelLoad_ae k U F] with x hx hg
  by_cases h : k < wkpBaseCoordinateCLM U x
  · exact hx.trans (ite_eq_left h)
  · rw [hx,ite_eq_right h,hg,ite_eq_right h]

 theorem halfspaceSuperlevelLoad_norm_ae_le {m : ℕ} (k : ℝ)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) (M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      k < wkpBaseCoordinateCLM U x → ‖F x‖ ≤ M) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      ‖halfspaceSuperlevelLoad k U F x‖ ≤ M := by
  filter_upwards [halfspaceSuperlevelLoad_ae k U F,hF] with x hx hfx
  rw [hx]
  by_cases h : k < wkpBaseCoordinateCLM U x
  · rw [ite_eq_left h]
    exact hfx h
  · simpa only [ite_eq_right h,norm_zero] using hM

 theorem halfspace_cutoff_active_load_norm_sq_le {m : ℕ}
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      k < wkpBaseCoordinateCLM U x → ‖F x‖ ≤ M)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1)
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞)
    (hηE : tsupport η.toFun ⊆ E) :
    ‖(testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η • halfspaceSuperlevelLoad k U F :
      DerivLp (m+1) 2 (HalfSpace.upper (m+1)))‖^2 ≤
      M^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x}) := by
  have h := halfspace_cutoff_superlevel_load_norm_sq_le (halfspaceSuperlevelLoad k U F) U k M hM
    (halfspaceSuperlevelLoad_norm_ae_le k U F M hM hF) η hη E hE hμE hηE
  simpa only [halfspaceSuperlevelLoad_idempotent] using h

end WeightedCalderon.Extension
