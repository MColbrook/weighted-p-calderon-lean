module

public import SmoothMetricExtension

/-! Compact-set version of the constructed smooth SPD tensor extension.
Treating an SPD conductivity tensor as a matrix field does not require the
dimension-greater-than-two determinant metric reduction, so dimension two
is retained. A genuine smooth cutoff and convex positivity construct the
global extension; no extension or positivity certificate is supplied.
Adapted with attribution from Codex AI's checked
SmoothMetricExtension.exists_global_smoothMetric_of_local; the compact-set
cutoff and positive-matrix facts are pinned Mathlib/EllipticPDE reuse.
New compact-set interface: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.ConductivityMetric

open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem exists_global_smoothSPD_near_compact
    (K U : Set (CalderonN.X n)) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g) :
    ∃ (V : Set (CalderonN.X n)) (G : CalderonN.MetricField n),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ CalderonN.SmoothMetric univ G ∧ EqOn G g V := by
  obtain ⟨χ,V,hχ,hχc,hχU,hV,hKV,hVU,hχone,hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact K U hK hU hKU
  refine ⟨V,cutoffMetric χ g,hV,hKV,hVU,⟨?_,?_⟩,?_⟩
  · intro i j
    have hprod : ContDiff ℝ ∞ (fun x => χ x * g x i j) := by
      apply BoundaryRapid.contDiff_of_smoothOn_zero_off_closed U (tsupport χ) hU
        (isClosed_tsupport χ) hχU _ (hχ.contDiffOn.mul (hg.1 i j))
      intro x hx
      simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    change ContDiffOn ℝ ∞
      (fun x => χ x * g x i j + (1-χ x) * (1 : CalderonN.Mat n) i j) univ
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
end
