module

public import GeometricTrace
public import WeakLinearOperations

/-!
# Actual linearity of the geometric trace on weak representatives

The coordinate proof adapts the already checked subtraction bridge in
GeometricTrace. Trace linearity is inherited from the actual bounded
geometric trace operator; equality of pointwise boundary restrictions is
not substituted for Sobolev trace equality.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev
open SobolevSpace.GraphSpace

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem MemW1p.toAtlasSobolev_add {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    {u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : MemW1p Ω p u g) (hv : MemW1p Ω p v h) :
    (hu.add hv).toAtlasSobolev = hu.toAtlasSobolev + hv.toAtlasSobolev := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply Lp.ext
  have hcoord :
      ((hu.toAtlasSobolev + hv.toAtlasSobolev :
        WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) :
          WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a =
      (hu.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a +
        (hv.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a := rfl
  rw [hcoord]
  filter_upwards [(hu.add hv).toAtlasSobolev_coordinate_ae a,
    hu.toAtlasSobolev_coordinate_ae a, hv.toAtlasSobolev_coordinate_ae a,
    Lp.coeFn_add
      ((hu.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a)
      ((hv.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a)]
    with x hsum hurow hvrow hclass
  rw [hclass, hsum, Pi.add_apply, hurow, hvrow]
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
  · simp only [atlasRows, firstOrderRows_baseIndex]
  · simp only [atlasRows, firstOrderRows_singleDerivIndex, WithLp.ofLp_add, Pi.add_apply]

theorem MemW1p.toAtlasSobolev_scale {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    {u : Space n → ℝ} {g : Space n → Space n} (c : ℝ) (hu : MemW1p Ω p u g) :
    (scale_memW1p c hu).toAtlasSobolev = c • hu.toAtlasSobolev := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply Lp.ext
  have hcoord :
      ((c • hu.toAtlasSobolev : WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) :
        WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a =
      c • (hu.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a := rfl
  rw [hcoord]
  filter_upwards [(scale_memW1p c hu).toAtlasSobolev_coordinate_ae a,
    hu.toAtlasSobolev_coordinate_ae a,
    Lp.coeFn_smul c ((hu.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a)]
    with x hscale hurow hclass
  rw [hclass, hscale, Pi.smul_apply, hurow]
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
  · simp only [atlasRows, firstOrderRows_baseIndex, smul_eq_mul]
  · simp only [atlasRows, firstOrderRows_singleDerivIndex, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

theorem geometricTrace_add {m : ℕ} (D : SmoothBoundedDomain (m + 1))
    {u v : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hu : MemW1p D.carrier p u g) (hv : MemW1p D.carrier p v h) :
    geometricTrace D (hu.add hv) = geometricTrace D hu + geometricTrace D hv := by
  let _ := D.geometricAtlas
  change SobolevSpace.Trace.C1.traceLp p (hu.add hv).toAtlasSobolev =
    SobolevSpace.Trace.C1.traceLp p hu.toAtlasSobolev + SobolevSpace.Trace.C1.traceLp p hv.toAtlasSobolev
  rw [MemW1p.toAtlasSobolev_add, map_add]

theorem geometricTrace_scale {m : ℕ} (D : SmoothBoundedDomain (m + 1))
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (c : ℝ) (hu : MemW1p D.carrier p u g) :
    geometricTrace D (scale_memW1p c hu) = c • geometricTrace D hu := by
  let _ := D.geometricAtlas
  change SobolevSpace.Trace.C1.traceLp p (scale_memW1p c hu).toAtlasSobolev =
    c • SobolevSpace.Trace.C1.traceLp p hu.toAtlasSobolev
  rw [MemW1p.toAtlasSobolev_scale, map_smul]

end WeightedCalderon.WeakProblem

end
