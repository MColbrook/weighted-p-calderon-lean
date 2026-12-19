module

public import SourceCappedNormalTrace
public import PDE.Spaces.Sobolev.Approximation.Density.UpToBoundary.Partition

/-! The actual source smooth bounded domain constructs the genuine geometric
inward partition used by native trace order/lattice arguments. No partition
or regularity certificate is added to the source inputs. Reuse PDEAtlas
Team Apache-2.0 actual smooth-to-C1 boundary and inward-ball/partition proofs;
source assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open SobolevSpace SobolevSpace.Boundary SobolevSpace.Approximation.UpToBoundary
open WeightedCalderon.WeakProblem
set_option autoImplicit false

 theorem exists_actual_source_inwardPartition {n : ℕ} [Fact (0 < n)]
    (D : SmoothBoundedDomain n) :
    Nonempty (InwardPartition (D.carrier : Set (Space n))) := by
  exact exists_inwardPartition D.carrier.isOpen D.bounded
    (hasC1Boundary_of_local_graph (D.smoothBoundary.hasContDiffGraphBoundary.hasC1GraphBoundary (by simp)))

end WeightedCalderon.CriticalRegularity
