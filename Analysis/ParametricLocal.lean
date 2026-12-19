module

public import ParametricSmooth
public import SourceExtension

/-!
# Local smooth parameter integration on an arbitrary open set

A cutoff in the slow variables extends the whole parameterized family,
without imposing compact support or analyticity in the periodic variable.
It reduces local integration to the proved global smooth theorem.
-/

@[expose] public section

namespace WeightedCalderon.Parametric

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiff_cutoff_smul (U : Set E) (hU : IsOpen U) (χ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U) (F : E × ℝ → G)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ))) :
    ContDiff ℝ ∞ (fun z : E × ℝ => χ z.1 • F z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 ∈ U
  · exact ((hχ.comp contDiff_fst).contDiffAt).smul
      (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩))
  · have houtside : z.1 ∉ tsupport χ := fun h => hz (hχU h)
    have hχzero : χ =ᶠ[𝓝 z.1] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds houtside] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    have hlift : (fun y : E × ℝ => χ y.1) =ᶠ[𝓝 z] (fun _ => 0) :=
      (continuous_fst.tendsto z).eventually hχzero
    have hzero : (fun y : E × ℝ => χ y.1 • F y) =ᶠ[𝓝 z] (fun _ => (0 : G)) := by
      filter_upwards [hlift] with y hy
      simp only [hy, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E × ℝ => (0 : G)) z)
      |>.congr_of_eventuallyEq hzero

/-- A globally smooth family agreeing with the original on an entire slow
neighbourhood and at every value of the fast variable. -/
theorem exists_localized_family [FiniteDimensional ℝ E]
    (U : Set E) (hU : IsOpen U) (F : E × ℝ → G)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ))) (x : E) (hx : x ∈ U) :
    ∃ (V : Set E) (H : E × ℝ → G), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContDiff ℝ ∞ H ∧ ∀ y ∈ V, ∀ t : ℝ, H (y, t) = F (y, t) := by
  obtain ⟨χ, V, hχ, _, hχU, hV, hxV, hVU, hχone, _⟩ :=
    Extension.exists_cutoff_one_near_compact ({x} : Set E) U (isCompact_singleton)
      hU (singleton_subset_iff.mpr hx)
  refine ⟨V, fun z => χ z.1 • F z, hV, hxV (mem_singleton x), hVU,
    contDiff_cutoff_smul U hU χ hχ hχU F hF, ?_⟩
  intro y hy t
  change χ y • F (y, t) = F (y, t)
  rw [hχone hy, one_smul]

theorem contDiff_slice (U : Set E) (hU : IsOpen U) (F : E × ℝ → G)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ))) (x : E) (hx : x ∈ U) :
    ContDiff ℝ ∞ (fun s => F (x, s)) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  exact (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ s⟩)).comp s
    ((contDiff_const.prodMk contDiff_id).contDiffAt)

theorem contDiffOn_intervalIntegral [FiniteDimensional ℝ E] [CompleteSpace G]
    (U : Set E) (hU : IsOpen U) (F : E × ℝ → G)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ))) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in a..b, F (x, t)) U := by
  intro x hx
  obtain ⟨V, H, hV, hxV, _, hH, heq⟩ := exists_localized_family U hU F hF x hx
  have hI := contDiff_intervalIntegral H hH a b
  have hevent : (fun y => ∫ t in a..b, F (y, t)) =ᶠ[𝓝 x]
      (fun y => ∫ t in a..b, H (y, t)) := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    apply intervalIntegral.integral_congr
    intro t _
    exact (heq y hy t).symm
  exact (hI.contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt

theorem contDiffOn_primitive [FiniteDimensional ℝ E] [CompleteSpace G]
    (U : Set E) (hU : IsOpen U) (F : E × ℝ → G)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => ∫ t in (0 : ℝ)..z.2, F (z.1, t))
      (U ×ˢ (univ : Set ℝ)) := by
  intro z hz
  obtain ⟨V, H, hV, hzV, _, hH, heq⟩ := exists_localized_family U hU F hF z.1 hz.1
  have hI := contDiff_primitive H hH
  have hevent : (fun y : E × ℝ => ∫ t in (0 : ℝ)..y.2, F (y.1, t)) =ᶠ[𝓝 z]
      (fun y : E × ℝ => ∫ t in (0 : ℝ)..y.2, H (y.1, t)) := by
    filter_upwards [(hV.prod isOpen_univ).mem_nhds ⟨hzV, mem_univ z.2⟩] with y hy
    apply intervalIntegral.integral_congr
    intro t _
    exact (heq y.1 hy.1 t).symm
  exact (hI.contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt

end

end WeightedCalderon.Parametric
