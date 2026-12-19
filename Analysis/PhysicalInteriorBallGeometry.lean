module
public import CompactChartLocalLipschitz
public import PDE.Spaces.Sobolev.Boundary.Geometry.TangentialNormal
import Mathlib.Tactic

/-! Genuine physical interior balls with radius proportional to chart height.
All geometric constants come from a fixed compact core and an actual C1 chart.
Both tangential and normal coordinate changes are bounded by the actual
continuous-linear split. No physical projection is assumed linear.
Codex AI, reusing attributed Mathlib/PDEAtlas proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open SobolevSpace.Trace.HalfSpace
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_compact_chart_component_geometry
    {m : ℕ}
    (T : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (hT : ContDiff ℝ 1 T)
    (K U : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) :
    ∃ r0 C : ℝ,0<r0 ∧ 1≤C ∧
      ∀ x∈K,∀ y∈closedBall x r0,
        y∈U ∧
        dist (splitTangentialNormal (T y)).1 (splitTangentialNormal (T x)).1≤C*dist y x ∧
        |T y (Fin.last m)-T x (Fin.last m)|≤C*dist y x := by
  obtain ⟨r0,C0,hr0,hC0,hLocal⟩ :=
    exists_uniform_compact_chart_local_lipschitz T hT K U hK hU hKU
  let L := (tangentialNormalContinuousLinearEquiv (n := m)).toContinuousLinearMap
  let B : ℝ := ‖L‖+1
  let C : ℝ := B*C0
  have hB : 1≤B := by dsimp [B]; exact le_add_of_nonneg_left (norm_nonneg _)
  have hC : 1≤C := by
    dsimp [C]
    nlinarith only [hB,hC0]
  refine ⟨r0,C,hr0,hC,?_⟩
  intro x hx y hy
  obtain ⟨hyU,hDist⟩ := hLocal x hx y hy
  have hPair : ‖splitTangentialNormal (T y)-splitTangentialNormal (T x)‖≤C*dist y x := by
    calc
      _ = ‖L (T y-T x)‖ := by
        rw [map_sub]
        rfl
      _ ≤ ‖L‖*‖T y-T x‖ := L.le_opNorm _
      _ ≤ B*‖T y-T x‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
      _ ≤ B*(C0*dist y x) :=
        mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hDist) (by linarith)
      _ = C*dist y x := by dsimp [C]; ring
  refine ⟨hyU,?_,?_⟩
  · have hh : dist (splitTangentialNormal (T y)).1 (splitTangentialNormal (T x)).1≤
        ‖splitTangentialNormal (T y)-splitTangentialNormal (T x)‖ := by
      simpa only [dist_eq_norm,Prod.fst_sub] using
        (norm_fst_le (splitTangentialNormal (T y)-splitTangentialNormal (T x)))
    exact hh.trans hPair
  · have hh : |T y (Fin.last m)-T x (Fin.last m)|≤
        ‖splitTangentialNormal (T y)-splitTangentialNormal (T x)‖ := by
      simpa only [Prod.snd_sub,splitTangentialNormal_snd,Real.norm_eq_abs] using
        (norm_snd_le (splitTangentialNormal (T y)-splitTangentialNormal (T x)))
    exact hh.trans hPair

theorem exists_uniform_compact_chart_physical_interior_ball
    {m : ℕ}
    (T : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (hT : ContDiff ℝ 1 T)
    (K U Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hSide : ∀ y∈U,y∈Ω↔0<T y (Fin.last m)) :
    ∃ r0 C : ℝ,0<r0 ∧ 1≤C ∧
      ∀ x∈K,∀ (t ρ : ℝ) (z : EuclideanSpace ℝ (Fin m)),
        t=T x (Fin.last m) → 0<t → t/(4*C)≤r0 → t≤ρ/2 →
        dist (splitTangentialNormal (T x)).1 z<ρ/2 →
        closedBall x (t/(4*C))⊆Ω∩U ∧
        ∀ y∈closedBall x (t/(4*C)),
          dist (splitTangentialNormal (T y)).1 z<ρ ∧
          3*t/4≤T y (Fin.last m) ∧ T y (Fin.last m)≤5*t/4 ∧
          0<T y (Fin.last m) ∧ T y (Fin.last m)≤ρ := by
  obtain ⟨r0,C,hr0,hC,hGeometry⟩ :=
    exists_uniform_compact_chart_component_geometry T hT K U hK hU hKU
  refine ⟨r0,C,hr0,hC,?_⟩
  intro x hx t ρ z ht htpos hRoom htρ hxz
  have hCp : 0<C := lt_of_lt_of_le zero_lt_one hC
  have hρp : 0<ρ := by linarith
  have hStep (y : EuclideanSpace ℝ (Fin (m+1)))
      (hy : y∈closedBall x (t/(4*C))) :
      y∈U ∧
      dist (splitTangentialNormal (T y)).1 (splitTangentialNormal (T x)).1≤t/4 ∧
      |T y (Fin.last m)-t|≤t/4 := by
    have hyr0 : y∈closedBall x r0 := (closedBall_subset_closedBall hRoom) hy
    obtain ⟨hyU,hTan,hNormal⟩ := hGeometry x hx y hyr0
    have hMul : C*dist y x≤t/4 := by
      calc
        _ ≤ C*(t/(4*C)) :=
          mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hCp.le
        _ = t/4 := by field_simp [hCp.ne'] <;> ring
    exact ⟨hyU,hTan.trans hMul,by simpa only [ht] using hNormal.trans hMul⟩
  have hEst (y : EuclideanSpace ℝ (Fin (m+1)))
      (hy : y∈closedBall x (t/(4*C))) :
      dist (splitTangentialNormal (T y)).1 z<ρ ∧
      3*t/4≤T y (Fin.last m) ∧ T y (Fin.last m)≤5*t/4 ∧
      0<T y (Fin.last m) ∧ T y (Fin.last m)≤ρ := by
    obtain ⟨hyU,hTan,hNormal⟩ := hStep y hy
    have hN := abs_le.mp hNormal
    have hTanZ : dist (splitTangentialNormal (T y)).1 z<ρ := by
      calc
        _ ≤ dist (splitTangentialNormal (T y)).1 (splitTangentialNormal (T x)).1+
          dist (splitTangentialNormal (T x)).1 z := dist_triangle _ _ _
        _ < ρ := by linarith
    exact ⟨hTanZ,by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨?_,hEst⟩
  intro y hy
  exact ⟨(hSide y (hStep y hy).1).mpr (hEst y hy).2.2.2.1,(hStep y hy).1⟩

end WeightedCalderon.CriticalRegularity
