module

public import ConductivityMetricSmooth
public import SourceExtension
public import SupportedSmoothExtension

/-!
# Constructed global smooth SPD metric extensions of actual local germs

A true smooth cutoff equal to one near the point interpolates the local
metric with the identity. Genuine zero germs prove global smoothness of
its entries, and convex positivity proves SPD everywhere. No metric
extension, positivity or regularity witness is supplied as an input.
Author: Codex AI. Reuses pinned Mathlib positive
matrix calculus and the attributed EllipticPDE/Mathlib smooth cutoffs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Set
open scoped ContDiff

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

def cutoffMetric (χ : CalderonN.X n → ℝ) (g : CalderonN.MetricField n)
    (x : CalderonN.X n) : CalderonN.Mat n :=
  χ x • g x + (1-χ x) • (1 : CalderonN.Mat n)

set_option maxHeartbeats 1500000 in
theorem exists_global_smoothMetric_of_local (U : Set (CalderonN.X n)) (hU : IsOpen U)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g)
    (P : CalderonN.X n) (hP : P ∈ U) :
    ∃ (V : Set (CalderonN.X n)) (G : CalderonN.MetricField n),
      IsOpen V ∧ P ∈ V ∧ V ⊆ U ∧ CalderonN.SmoothMetric univ G ∧ EqOn G g V := by
  obtain ⟨χ,V,hχ,hχc,hχU,hV,hPV,hVU,hχone,hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact ({P} : Set (CalderonN.X n)) U
      isCompact_singleton hU (singleton_subset_iff.mpr hP)
  refine ⟨V,cutoffMetric χ g,hV,hPV (mem_singleton P),hVU,⟨?_,?_⟩,?_⟩
  · intro i j
    have hprod : ContDiff ℝ ∞ (fun x ↦ χ x * g x i j) := by
      apply BoundaryRapid.contDiff_of_smoothOn_zero_off_closed U (tsupport χ) hU
        (isClosed_tsupport χ) hχU _ (hχ.contDiffOn.mul (hg.1 i j))
      intro x hx
      simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    change ContDiffOn ℝ ∞ (fun x ↦ χ x * g x i j + (1-χ x) * (1 : CalderonN.Mat n) i j) univ
    exact (hprod.add ((contDiff_const.sub hχ).mul contDiff_const)).contDiffOn
  · intro x hx
    by_cases hz : χ x = 0
    · simpa only [cutoffMetric,hz,zero_smul,sub_zero,one_smul,zero_add] using
        (Matrix.PosDef.one : (1 : CalderonN.Mat n).PosDef)
    · have hpos : 0 < χ x := lt_of_le_of_ne (hχrange x).1 (Ne.symm hz)
      have hxU : x ∈ U := hχU (subset_tsupport χ hz)
      exact ((hg.2 x hxU).smul hpos).add_posSemidef
        ((Matrix.PosSemidef.one : (1 : CalderonN.Mat n).PosSemidef).smul
          (sub_nonneg.mpr (hχrange x).2))
  · intro x hx
    simp only [cutoffMetric,hχone hx,one_smul,sub_self,zero_smul,add_zero]

end WeightedCalderon.ConductivityMetric
