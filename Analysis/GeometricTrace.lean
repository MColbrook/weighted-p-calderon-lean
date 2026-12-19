module

public import GeometricBoundary
public import PDEAtlasTraceBridge
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ZeroTrace

/-!
# Actual geometric Sobolev trace of the manuscript's weak representatives

A finite C1 atlas is constructed from the manuscript's actual smooth domain.
The physical trace takes values in Lp of the intrinsic Hausdorff surface
measure. Its zero kernel is exactly the original simultaneous C∞ closure,
and equality of geometric traces is exactly the original quotient trace.

Geometric trace and its proved kernel: PDEAtlas Team, Apache-2.0, immutable
commit `5667695a5658fd715b2b0066e961f33fe056b258`, selectively backported and
kernel-rechecked in Lean 4.35.0. No new trace property is assumed.
Author of the new bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Choose the finite operational atlas that was proved to exist from the
source's actual local smooth defining functions. -/
@[instance_reducible]
def SmoothBoundedDomain.geometricAtlas (D : SmoothBoundedDomain (m + 1)) :
    SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) (D.carrier : Set (Space (m + 1))) := by
  letI : Fact (0 < m + 1) := ⟨Nat.succ_pos m⟩
  exact Classical.choice D.nonemptyExtensionAtlas

/-- The actual physical geometric Sobolev trace, with actual intrinsic
Hausdorff surface measure on the source domain's boundary. -/
def geometricTrace (D : SmoothBoundedDomain (m + 1))
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hu : MemW1p D.carrier p u g) :
    Lp ℝ (ENNReal.ofReal p) (surfaceMeasure (D.carrier : Set (Space (m + 1)))) :=
  letI := D.geometricAtlas
  SobolevSpace.Trace.C1.traceLp p hu.toAtlasSobolev

/-- The actual geometric trace vanishes exactly for the original genuine
smooth function/gradient approximation model. -/
theorem geometricTrace_eq_zero_iff (D : SmoothBoundedDomain (m + 1))
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hu : MemW1p D.carrier p u g) :
    geometricTrace D hu = 0 ↔ HasZeroTrace D.carrier p u g := by
  letI := D.geometricAtlas
  change SobolevSpace.Trace.C1.traceLp p hu.toAtlasSobolev = 0 ↔ _
  exact (SobolevSpace.Trace.C1.traceLp_eq_zero_iff_mem_Wkp0 p hu.toAtlasSobolev).trans
    (hasZeroTrace_iff_atlasW0 hu).symm

/-- The proved representative-to-Sobolev construction respects subtraction. -/
theorem MemW1p.toAtlasSobolev_sub {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)}
    {u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : MemW1p Ω p u g) (hv : MemW1p Ω p v h) :
    (hu.sub hv).toAtlasSobolev = hu.toAtlasSobolev - hv.toAtlasSobolev := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply Lp.ext
  have hsubcoord :
      ((hu.toAtlasSobolev - hv.toAtlasSobolev :
        WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) :
          WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a =
      (hu.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a -
        (hv.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a := rfl
  rw [hsubcoord]
  filter_upwards [(hu.sub hv).toAtlasSobolev_coordinate_ae a,
    hu.toAtlasSobolev_coordinate_ae a, hv.toAtlasSobolev_coordinate_ae a,
    Lp.coeFn_sub
      ((hu.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a)
      ((hv.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a)]
    with x hsub hurow hvrow hclass
  rw [hclass, hsub, Pi.sub_apply, hurow, hvrow]
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
  · simp only [atlasRows, firstOrderRows_baseIndex]
  · simp only [atlasRows, firstOrderRows_singleDerivIndex, WithLp.ofLp_sub, Pi.sub_apply]

/-- Two actual weak representatives have the same physical geometric trace
exactly when their difference belongs to the original genuine W₀ closure. -/
theorem geometricTrace_eq_iff_sameTrace (D : SmoothBoundedDomain (m + 1))
    {u v : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hu : MemW1p D.carrier p u g) (hv : MemW1p D.carrier p v h) :
    geometricTrace D hu = geometricTrace D hv ↔ SameTrace D.carrier p u v g h := by
  have hsub : geometricTrace D (hu.sub hv) = geometricTrace D hu - geometricTrace D hv := by
    letI := D.geometricAtlas
    change SobolevSpace.Trace.C1.traceLp p (hu.sub hv).toAtlasSobolev =
      SobolevSpace.Trace.C1.traceLp p hu.toAtlasSobolev -
        SobolevSpace.Trace.C1.traceLp p hv.toAtlasSobolev
    rw [MemW1p.toAtlasSobolev_sub, map_sub]
  rw [← sub_eq_zero, ← hsub, geometricTrace_eq_zero_iff]
  rfl

end WeightedCalderon.WeakProblem
