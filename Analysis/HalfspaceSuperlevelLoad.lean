module
public import HalfspaceTraceVectorEnergy

/-! Actual superlevel restrictions for a full vector divergence load.
The true hard-tail derivative and the true cutoff product rule show that
EVERY weak row of the genuine H10 test vanishes off the upper set.
Consequently restricting each actual L2 load to that measurable set leaves
its pairing with this test unchanged. This is a one-test identity; it does
not assert a different PDE against all H10 tests. No continuity or whole
state zero trace is assumed, and the halfspace need not have finite volume.
Reuse: PDEAtlas Apache-2.0 actual ACL/cutoff/tail graph proofs at immutable
5667695a5658fd715b2b0066e961f33fe056b258, and the attributed indicator/toLp
argument from BoundaryDivergenceTest. New proof: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 def halfspaceSuperlevelLoad {m : ℕ} (k : ℝ)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :
    DerivLp (m+1) 2 (HalfSpace.upper (m+1)) := by
  let E := {x | k < wkpBaseCoordinateCLM U x}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  exact ((Lp.memLp F).indicator hE.nullMeasurableSet).toLp _

 theorem halfspaceSuperlevelLoad_ae {m : ℕ} (k : ℝ)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :
    (halfspaceSuperlevelLoad k U F : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => if k < wkpBaseCoordinateCLM U x then F x else 0 := by
  unfold halfspaceSuperlevelLoad
  exact MemLp.coeFn_toLp _

 theorem halfspace_upper_test_derivative_zero_off {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (hv : v.val = cutoffCLM ψ (halfspaceUpperTailState k hk U)) (i : Fin (m+1)) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      ¬k < wkpBaseCoordinateCLM U x → derivCoordCLM i v x = 0 := by
  let T := halfspaceUpperTailState k hk U
  have hd : (derivCoordCLM i v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fun x =>
        ψ x*wkpCoordinateCLM (singleDerivIndex (m+1) i) T x+
          PDE.iteratedPartialDeriv [i] ψ.toFun x*wkpBaseCoordinateCLM T x := by
    change (wkpCoordinateCLM (singleDerivIndex (m+1) i) v.val :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[_] _
    rw [hv]
    exact cutoffCLM_singleDeriv_apply_ae ψ T i
  filter_upwards [hd,halfspaceUpperTailState_derivative_ae k hk U i,
    halfspaceUpperTailState_base_ae k hk U] with x hx hdx hbase hnot
  have hdt : wkpCoordinateCLM (singleDerivIndex (m+1) i) T x = 0 :=
    hdx.trans (ite_eq_right hnot)
  have ht : wkpBaseCoordinateCLM T x = 0 :=
    hbase.trans (max_eq_right (sub_nonpos.mpr (le_of_not_gt hnot)))
  simp only [hx,hdt,ht,mul_zero,add_zero]

 theorem halfspace_upper_test_inner_superlevel {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (hv : v.val = cutoffCLM ψ (halfspaceUpperTailState k hk U)) (i : Fin (m+1)) :
    ⟪F,derivCoordCLM i v⟫ = ⟪halfspaceSuperlevelLoad k U F,derivCoordCLM i v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [halfspaceSuperlevelLoad_ae k U F,
    halfspace_upper_test_derivative_zero_off U k hk ψ v hv i] with x hx hz
  by_cases h : k < wkpBaseCoordinateCLM U x
  · rw [hx,ite_eq_left h]
  · simp only [hz h,inner_zero_right]

end WeightedCalderon.Extension
