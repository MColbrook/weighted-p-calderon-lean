module
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

/-! Genuine quantitative gluing across a linear halfspace. The separating
point is constructed on the actual segment, with both distances controlled
by the original point distance. Matching one-sided Holder functions therefore
retain the SAME exponent across the face. This is an auxiliary to actual
scalar reflection extensions, not original PDE boundary regularity.
New proof: Codex AI. Reuse: pinned Apache-2.0 Mathlib normed-space,
linear-map, metric Holder and real-power calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem exists_linear_face_point_with_distance_control
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E →L[ℝ] ℝ) (x y : E) (hx : ell x < 0) (hy : 0 ≤ ell y) :
    ∃ z : E, ell z = 0 ∧ dist x z ≤ dist x y ∧ dist z y ≤ dist x y := by
  have hden : 0 < ell y-ell x := by linarith
  let t : ℝ := -ell x/(ell y-ell x)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  let z : E := (1-t) • x+t • y
  have hz : ell z=0 := by
    simp only [z,map_add,map_smul,smul_eq_mul]
    dsimp only [t]
    field_simp
    <;> ring
  have hzx : z-x=t • (y-x) := by dsimp only [z]; module
  have hzy : z-y=(1-t) • (x-y) := by dsimp only [z]; module
  refine ⟨z,hz,?_,?_⟩
  · calc
      dist x z = t*‖y-x‖ := by
        rw [dist_comm x z,dist_eq_norm,hzx,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg ht0]
      _ ≤ 1*‖y-x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ = dist x y := by rw [one_mul,←dist_eq_norm,dist_comm y x]
  · calc
      dist z y = (1-t)*‖x-y‖ := by
        rw [dist_eq_norm,hzy,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      _ ≤ 1*‖x-y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = dist x y := by rw [one_mul,←dist_eq_norm]

theorem holderWith_piecewise_linear_halfspaces
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    (ell : E →L[ℝ] ℝ) (fm fp : E → F) (Cm Cp a : ℝ≥0)
    (hm : HolderOnWith Cm a fm {x | ell x ≤ 0})
    (hp : HolderOnWith Cp a fp {x | 0 ≤ ell x})
    (hface : ∀ z : E,ell z=0 → fm z=fp z) :
    HolderWith (Cm+Cp) a (fun x => if ell x<0 then fm x else fp x) := by
  classical
  have hcross (x y : E) (hx : ell x<0) (hy : 0≤ell y) :
      dist (fm x) (fp y) ≤ ((Cm+Cp : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by
    obtain ⟨z,hz,hxz,hzy⟩ := exists_linear_face_point_with_distance_control ell x y hx hy
    have hzm : z∈{x | ell x≤0} := by change ell z≤0; rw [hz]
    have hzp : z∈{x | 0≤ell x} := by change 0≤ell z; rw [hz]
    calc
      dist (fm x) (fp y) ≤ dist (fm x) (fm z)+dist (fm z) (fp y) :=
        dist_triangle _ _ _
      _ = dist (fm x) (fm z)+dist (fp z) (fp y) := by rw [hface z hz]
      _ ≤ (Cm : ℝ)*dist x y^(a : ℝ)+(Cp : ℝ)*dist x y^(a : ℝ) :=
        add_le_add (hm.dist_le_of_le hx.le hzm hxz)
          (hp.dist_le_of_le hzp hy hzy)
      _ = _ := by rw [NNReal.coe_add]; ring
  have hbound (x y : E) :
      dist (if ell x<0 then fm x else fp x) (if ell y<0 then fm y else fp y) ≤
        ((Cm+Cp : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by
    have hpow : 0≤dist x y^(a : ℝ) := Real.rpow_nonneg dist_nonneg _
    by_cases hx : ell x<0
    · by_cases hy : ell y<0
      · simp only [if_pos hx,if_pos hy]
        have h := hm.dist_le hx.le hy.le
        rw [NNReal.coe_add]
        nlinarith [Cm.coe_nonneg,Cp.coe_nonneg]
      · simp only [if_pos hx,if_neg hy]
        exact hcross x y hx (le_of_not_gt hy)
    · by_cases hy : ell y<0
      · simp only [if_neg hx,if_pos hy]
        rw [dist_comm (fp x) (fm y)]
        simpa only [dist_comm y x] using hcross y x hy (le_of_not_gt hx)
      · simp only [if_neg hx,if_neg hy]
        have h := hp.dist_le (le_of_not_gt hx) (le_of_not_gt hy)
        rw [NNReal.coe_add]
        nlinarith [Cm.coe_nonneg,Cp.coe_nonneg]
  intro x y
  rw [edist_nndist,edist_nndist,
    ←ENNReal.coe_rpow_of_nonneg _ a.coe_nonneg,←ENNReal.coe_mul]
  apply ENNReal.coe_le_coe.mpr
  exact_mod_cast hbound x y

end WeightedCalderon.CriticalRegularity
