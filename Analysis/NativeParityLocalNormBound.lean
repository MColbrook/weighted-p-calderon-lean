module
public import NativeParityLpProduct
/-! True local AE bounds for actual parity extension, using attributed native
reflection and Mathlib measure transport. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem nativeParityExtend_local_norm_bound {n : ℕ} [Fact (0 < n)]
    {p : ENNReal} [Fact (1 ≤ p)] (b : Bool)
    (u : DerivLp n p (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P∈HalfSpace.boundary n)
    (R B : ℝ)
    (hBound : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      x∈ball P R → ‖u x‖ ≤ B) :
    ∀ᵐ x ∂volume,x∈ball P R → ‖nativeParityExtend b u x‖ ≤ B := by
  have hPiece := nativeParityExtend_piecewise_of_ae_eq b u u EventuallyEq.rfl
  have hUpper : ∀ᵐ x ∂volume,x∈HalfSpace.upper n → x∈ball P R → ‖u x‖ ≤ B :=
    (ae_restrict_iff' (HalfSpace.measurableSet_upper (n := n))).1 hBound
  have hLower0 : ∀ᵐ x ∂volume.restrict (HalfSpace.lower n),
      HalfSpace.reflect n x∈ball P R → ‖u (HalfSpace.reflect n x)‖ ≤ B :=
    (HalfSpace.measurePreserving_reflect_restrict_lower (n := n)).quasiMeasurePreserving.ae hBound
  have hLower : ∀ᵐ x ∂volume,x∈HalfSpace.lower n →
      HalfSpace.reflect n x∈ball P R → ‖u (HalfSpace.reflect n x)‖ ≤ B :=
    (ae_restrict_iff' (HalfSpace.measurableSet_lower (n := n))).1 hLower0
  filter_upwards [hPiece,hUpper,hLower,
    compl_mem_ae_iff.mpr (HalfSpace.volume_boundary (n := n))] with x he hu hl hn hx
  by_cases hxU : x∈HalfSpace.upper n
  · rw [he,if_pos hxU]
    exact hu hxU hx
  · have hxL : x∈HalfSpace.lower n := by
      change x (PDE.Common.lastIndex (n := n))<0
      change x (PDE.Common.lastIndex (n := n))≠0 at hn
      change ¬0<x (PDE.Common.lastIndex (n := n)) at hxU
      exact lt_of_le_of_ne (le_of_not_gt hxU) hn
    have hb := hl hxL ((native_reflect_mem_boundary_ball_iff P hP R x).2 hx)
    rw [he,if_neg hxU]
    cases b <;> simpa using hb

end WeightedCalderon.CriticalRegularity
end
