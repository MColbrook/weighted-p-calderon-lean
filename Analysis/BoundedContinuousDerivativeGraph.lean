module
public import BoundedHolderBanachSpace
/-! Actual first-derivative graphs of bounded continuous jet readings are
closed. The proof uses Mathlib's genuine uniform-limit derivative theorem;
no differentiability of a limit is assumed. New proof: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
universe u v w
variable (X : Type u) [MetricSpace X]
variable (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]

def boundedDerivativeGraph (r : V → X) (U : Set V) (hU : IsOpen U) :
    ClosedSubmodule ℝ ((X →ᵇ E) × (X →ᵇ (V →L[ℝ] E))) where
  carrier := {z | ∀ x∈U, HasFDerivAt (fun y => z.1 (r y)) (z.2 (r x)) x}
  zero_mem' := by
    intro x hx
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x)
  add_mem' := by
    intro z w hz hw x hx
    change HasFDerivAt (fun y => z.1 (r y)+w.1 (r y))
      (z.2 (r x)+w.2 (r x)) x
    exact (hz x hx).add (hw x hx)
  smul_mem' := by
    intro t z hz x hx
    change HasFDerivAt (fun y => t • z.1 (r y)) (t • z.2 (r x)) x
    exact (hz x hx).const_smul t
  isClosed' := by
    refine IsSeqClosed.isClosed ?_
    intro zseq z hz hconv
    have h0 : Tendsto (fun n => (zseq n).1) atTop (𝓝 z.1) :=
      (continuous_fst.tendsto z).comp hconv
    have h1 : Tendsto (fun n => (zseq n).2) atTop (𝓝 z.2) :=
      (continuous_snd.tendsto z).comp hconv
    have hu0 := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h0).comp r
    have hu1 := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h1).comp r
    intro x hx
    exact hasFDerivAt_of_tendstoUniformlyOn hU hu1.tendstoUniformlyOn
      (fun n y hy => hz n y hy) (fun y hy => hu0.tendsto_at y) hx

instance boundedDerivativeGraph_complete (r : V → X) (U : Set V)
    (hU : IsOpen U) [CompleteSpace E] :
    CompleteSpace (boundedDerivativeGraph X V E r U hU) := by
  infer_instance

end WeightedCalderon.HolderBanach
end
