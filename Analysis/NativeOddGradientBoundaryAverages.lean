module
public import NativeParityLpProduct
public import NativeOddH10Reflection
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic

/-! Exact reflection parity of actual Lp classes, and zero TANGENTIAL gradient
averages of a genuine odd H10 reflection on every boundary-centred ball.
The proof uses the true measure-preserving reflection and actual AE
representatives; no pointwise parity certificate or boundary derivative value
is supplied. These are genuine scalar averages, preparatory to transporting
the normalized boundary mean-square estimate to the original gradient.
Reuse: attributed pinned PDEAtlas reflection/trace graph and Mathlib Bochner
change of variables/averages. New proofs: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem nativeParityExtend_reflect_ae
    {n : ℕ} [Fact (0 < n)] {p : ENNReal} [Fact (1 ≤ p)]
    (b : Bool) (u : DerivLp n p (HalfSpace.upper n)) :
    (fun x => nativeParityExtend b u (HalfSpace.reflect n x))
      =ᵐ[volume] (fun x => if b then nativeParityExtend b u x
        else -nativeParityExtend b u x) := by
  have he := nativeParityExtend_piecewise_of_ae_eq b u
    (fun x => u x) Filter.EventuallyEq.rfl
  have hr := (HalfSpace.measurePreserving_reflect (n := n)).quasiMeasurePreserving.ae he
  filter_upwards [he,hr,compl_mem_ae_iff.mpr (HalfSpace.volume_boundary (n := n))]
    with x hx hxr hboundary
  have hne : x (PDE.Common.lastIndex (n := n)) ≠ 0 := hboundary
  rw [hxr,hx]
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hxU : x ∉ HalfSpace.upper n := by
      change ¬0 < x (PDE.Common.lastIndex (n := n))
      exact not_lt.mpr hn.le
    have hrU : HalfSpace.reflect n x ∈ HalfSpace.upper n :=
      (HalfSpace.mem_upper_reflect_iff (n := n) x).mpr hn
    cases b <;> simp [hxU,hrU,HalfSpace.reflect_involutive (n := n) x]
  · have hxU : x ∈ HalfSpace.upper n := hp
    have hrU : HalfSpace.reflect n x ∉ HalfSpace.upper n := by
      rw [HalfSpace.mem_upper_reflect_iff]
      change ¬x (PDE.Common.lastIndex (n := n)) < 0
      exact not_lt.mpr hp.le
    cases b <;> simp [hxU,hrU,HalfSpace.reflect_involutive (n := n) x]

theorem nativeOddLp_average_boundary_ball_zero
    {n : ℕ} [Fact (0 < n)]
    (u : DerivLp n 2 (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R : ℝ) :
    (⨍ x in ball P R,nativeParityExtend false u x) = 0 := by
  have hpre : HalfSpace.reflect n ⁻¹' ball P R = ball P R := by
    ext x
    exact native_reflect_mem_boundary_ball_iff P hP R x
  have hMP : MeasurePreserving (HalfSpace.reflect n)
      (volume.restrict (ball P R)) (volume.restrict (ball P R)) := by
    simpa only [hpre] using
      (HalfSpace.measurePreserving_reflect (n := n)).restrict_preimage (s := ball P R) isOpen_ball.measurableSet
  have hemb : MeasurableEmbedding (HalfSpace.reflect n) := by
    simpa using (HalfSpace.reflectLinearIsometryEquiv (n := n)).toHomeomorph.measurableEmbedding
  have hi := hMP.integral_comp hemb (fun x => nativeParityExtend false u x)
  have hanti : (∫ x in ball P R,nativeParityExtend false u (HalfSpace.reflect n x)) =
      -(∫ x in ball P R,nativeParityExtend false u x) := by
    calc
      _ = ∫ x in ball P R,-nativeParityExtend false u x := by
        apply integral_congr_ae
        exact ae_restrict_of_ae (nativeParityExtend_reflect_ae false u)
      _ = _ := integral_neg _
  have hz : (∫ x in ball P R,nativeParityExtend false u x) = 0 := by
    linarith only [hi,hanti]
  rw [setAverage_eq,hz,smul_zero]

theorem nativeOddH10_tangential_average_boundary_ball_zero
    {n : ℕ} [Fact (0 < n)]
    (U : H10SpaceOn n (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (R : ℝ)
    (i : Fin n) (hi : i ≠ PDE.Common.lastIndex (n := n)) :
    (⨍ x in ball P R,wkpCoordinateCLM (singleDerivIndex n i) (nativeOddH10 U) x) = 0 := by
  rw [nativeOddH10_coordinate,if_neg hi]
  simpa [nativeParityExtend] using nativeOddLp_average_boundary_ball_zero
    (wkpCoordinateCLM (singleDerivIndex n i)
      (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))) P hP R

end WeightedCalderon.CriticalRegularity
