module
public import ActualBoundaryLocalizedCoordinates
public import ActualBoundedC2HolderAffine
import Mathlib.Tactic
/-! The FULL real boundary C2,alpha atlas norm topology on the ENTIRE actual
frontier. Membership requires actual C2 localized chart functions and finite
actual second-jet Holder seminorms; smooth functions are not completed.
Each coordinate has genuine compact support, so all lower jet sup bounds are
derived. Distance is the finite sum of actual value/D1/D2 sup distances and
actual D2 Holder seminorms. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter SobolevSpace SobolevSpace.Trace.C1
open scoped ContDiff NNReal Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def ActualBoundaryC2Holder (a : ℝ≥0) :=
  {f : frontier Ω → ℝ // ∀ i : Fin A.N,
    ContDiff ℝ 2 (actualBoundaryLocalizedCoordinate f i) ∧
    MemHolder a (iteratedFDeriv ℝ 2 (actualBoundaryLocalizedCoordinate f i))}

def actualBoundaryC2HolderFrame {a : ℝ≥0}
    (f : ActualBoundaryC2Holder (Ω := Ω) a) (i : Fin A.N) :
    ActualBoundedC2Holder (E := EuclideanSpace ℝ (Fin m)) (F := ℝ) a :=
  ⟨actualBoundaryLocalizedCoordinate f.1 i,(f.2 i).1,
    fun j hj => ((f.2 i).1.continuous_iteratedFDeriv (by exact_mod_cast hj)).bounded_above_of_compact_support
      ((actual_boundary_localized_coordinate_hasCompactSupport f.1 i).iteratedFDeriv j),
    (f.2 i).2⟩

def actualBoundaryC2HolderNorm {a : ℝ≥0}
    (f : ActualBoundaryC2Holder (Ω := Ω) a) : ℝ :=
  ∑ i : Fin A.N,actualC2HolderNorm (actualBoundaryC2HolderFrame f i)

def actualBoundaryC2HolderDistance {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (Ω := Ω) a) : ℝ :=
  ∑ i : Fin A.N,dist (actualBoundaryC2HolderFrame f i) (actualBoundaryC2HolderFrame h i)

instance actualBoundaryC2HolderMetric (a : ℝ≥0) :
    MetricSpace (ActualBoundaryC2Holder (Ω := Ω) a) where
  dist := actualBoundaryC2HolderDistance
  dist_self f := by simp only [actualBoundaryC2HolderDistance,dist_self,Finset.sum_const_zero]
  dist_comm f h := by simp only [actualBoundaryC2HolderDistance,dist_comm]
  dist_triangle f g h := by
    dsimp only [actualBoundaryC2HolderDistance]
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => dist_triangle _ _ _)
  eq_of_dist_eq_zero := by
    intro f h he
    apply Subtype.ext
    apply actual_boundary_localized_coordinates_injective
    funext i
    have h0 : dist (actualBoundaryC2HolderFrame f i) (actualBoundaryC2HolderFrame h i)=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => dist_nonneg)).mp he i (Finset.mem_univ _)
    have hEq : actualBoundaryC2HolderFrame f i=actualBoundaryC2HolderFrame h i :=
      eq_of_dist_eq_zero h0
    exact congrArg (fun q : ActualBoundedC2Holder
      (E := EuclideanSpace ℝ (Fin m)) (F := ℝ) a => q.1) hEq

def actualBoundaryC2HolderAffine {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (Ω := Ω) a) (t : ℝ) :
    ActualBoundaryC2Holder (Ω := Ω) a := by
  refine ⟨f.1+t • h.1,fun i => ?_⟩
  refine ⟨?_,?_⟩
  · rw [actual_boundary_localized_coordinate_affine]
    exact (f.2 i).1.add ((h.2 i).1.const_smul t)
  · rw [actual_boundary_localized_coordinate_affine]
    have hh := (actualC2HolderAffine (actualBoundaryC2HolderFrame f i)
      (actualBoundaryC2HolderFrame h i) t).2.2.2
    exact hh

theorem actualBoundaryC2HolderAffine_frame {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (Ω := Ω) a) (t : ℝ) (i : Fin A.N) :
    actualBoundaryC2HolderFrame (actualBoundaryC2HolderAffine f h t) i=
      actualC2HolderAffine (actualBoundaryC2HolderFrame f i)
        (actualBoundaryC2HolderFrame h i) t := by
  apply Subtype.ext
  exact actual_boundary_localized_coordinate_affine f.1 h.1 t i

theorem actualBoundaryC2HolderAffine_distance {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (Ω := Ω) a) (t s : ℝ) :
    dist (actualBoundaryC2HolderAffine f h t) (actualBoundaryC2HolderAffine f h s)=
      ‖t-s‖*actualBoundaryC2HolderNorm h := by
  change actualBoundaryC2HolderDistance _ _=_
  dsimp only [actualBoundaryC2HolderDistance,actualBoundaryC2HolderNorm]
  simp_rw [actualBoundaryC2HolderAffine_frame,actualC2HolderAffine_distance]
  exact (Finset.mul_sum _ _ _).symm

theorem actualBoundaryC2HolderAffine_tendsto_zero {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (Ω := Ω) a) :
    Tendsto (actualBoundaryC2HolderAffine f h) (𝓝 0) (𝓝 f) := by
  have hN : 0 ≤ actualBoundaryC2HolderNorm h :=
    Finset.sum_nonneg (fun i _ => actualC2HolderNorm_nonneg (actualBoundaryC2HolderFrame h i))
  have hLip : LipschitzWith (Real.toNNReal (actualBoundaryC2HolderNorm h))
      (actualBoundaryC2HolderAffine f h) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [actualBoundaryC2HolderAffine_distance,Real.coe_toNNReal _ hN,Real.dist_eq]
    exact le_of_eq (mul_comm _ _)
  have h0 : actualBoundaryC2HolderAffine f h 0=f := by
    apply Subtype.ext
    change f.1+0 • h.1=f.1
    simp only [zero_smul,add_zero]
  have ht : Tendsto (actualBoundaryC2HolderAffine f h) (𝓝 0)
      (𝓝 (actualBoundaryC2HolderAffine f h 0)) := hLip.continuous.continuousAt
  simpa only [h0] using ht

theorem actualBoundaryC2Holder_eventually_affine_in_open {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (Ω := Ω) a)
    (U : Set (ActualBoundaryC2Holder (Ω := Ω) a)) (hU : IsOpen U) (hf : f ∈ U) :
    ∀ᶠ t : ℝ in 𝓝 0,actualBoundaryC2HolderAffine f h t ∈ U :=
  actualBoundaryC2HolderAffine_tendsto_zero f h (hU.mem_nhds hf)

end WeightedCalderon.CriticalRegularity
