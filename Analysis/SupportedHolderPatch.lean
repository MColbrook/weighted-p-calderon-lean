module
public import ContinuousPowerHolder
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic
/-! Uniform Holder control for a supported local patch. Compact containment
constructs the separation radius; constants precede every function.
Codex AI; reuse attributed actual Holder constructor and pinned
Apache-2.0 Mathlib compact-thickening/real-power proofs. Auxiliary only. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem exists_uniform_supported_holder_constant
    {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    (K U S : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (C a M : ℝ≥0) :
    ∃ Cext : ℝ≥0,∀ f : X → F,
      (∀ x,x∉K → f x=0) → (∀ x∈K,‖f x‖≤(M : ℝ)) →
      HolderOnWith C a f (S∩U) → HolderOnWith Cext a f S := by
  obtain ⟨d,hd,hRoom⟩ := hK.exists_thickening_subset_open hU hKU
  let A : ℝ≥0 := ⟨2*(M : ℝ)/d^(a : ℝ),by positivity⟩
  refine ⟨C+A,?_⟩
  intro f hZero hCap hLocal
  apply actual_holderOnWith_of_norm_distance_bound f S (C+A) a
  intro x hx y hy
  have hAll (z : X) : ‖f z‖≤(M : ℝ) := by
    by_cases hz : z∈K
    · exact hCap z hz
    · rw [hZero z hz,norm_zero]; exact M.coe_nonneg
  have hPower : 0≤dist x y^(a : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hC : (C : ℝ)*dist x y^(a : ℝ)≤((C+A : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by
    exact mul_le_mul_of_nonneg_right (by
      rw [NNReal.coe_add]; exact le_add_of_nonneg_right A.coe_nonneg) hPower
  have hA : (A : ℝ)*dist x y^(a : ℝ)≤((C+A : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by
    exact mul_le_mul_of_nonneg_right (by
      rw [NNReal.coe_add]; exact le_add_of_nonneg_left C.coe_nonneg) hPower
  by_cases hClose : dist x y<d
  · by_cases hxK : x∈K
    · have hxU : x∈U := hKU hxK
      have hyU : y∈U := hRoom (mem_thickening_iff.mpr
        ⟨x,hxK,by simpa only [dist_comm y x] using hClose⟩)
      have hb := hLocal.dist_le (show x∈S∩U from ⟨hx,hxU⟩)
        (show y∈S∩U from ⟨hy,hyU⟩)
      have hb' : Norm.norm (f x-f y)<=(C : Real)*dist x y^(a : Real) := by simpa only [dist_eq_norm] using hb
      exact hb'.trans hC
    · by_cases hyK : y∈K
      · have hyU : y∈U := hKU hyK
        have hxU : x∈U := hRoom (mem_thickening_iff.mpr ⟨y,hyK,hClose⟩)
        have hb := hLocal.dist_le (show x∈S∩U from ⟨hx,hxU⟩)
          (show y∈S∩U from ⟨hy,hyU⟩)
        have hb' : Norm.norm (f x-f y)<=(C : Real)*dist x y^(a : Real) := by simpa only [dist_eq_norm] using hb
        exact hb'.trans hC
      · rw [hZero x hxK,hZero y hyK,sub_self,norm_zero]; positivity
  · have hdxy : d≤dist x y := le_of_not_gt hClose
    have hCompare := Real.rpow_le_rpow hd.le hdxy a.coe_nonneg
    have hExact : (A : ℝ)*d^(a : ℝ)=2*(M : ℝ) := by
      change (2*(M : Real)/d^(a : Real))*d^(a : Real)=2*(M : Real)
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hd (a : Real))]
    have hLarge : 2*(M : ℝ)≤(A : ℝ)*dist x y^(a : ℝ) := by
      rw [←hExact]; exact mul_le_mul_of_nonneg_left hCompare A.coe_nonneg
    have hNorm : ‖f x-f y‖≤2*(M : ℝ) :=
      (norm_sub_le _ _).trans (by nlinarith only [hAll x,hAll y])
    exact hNorm.trans (hLarge.trans hA)
end WeightedCalderon.CriticalRegularity
