module

public import ApproximationPeriodicity
public import SourceExtension

/-!
# Genuine smooth localization from an open small-parameter strip

A real height cutoff, constructed by the proved smooth cutoff theorem,
makes the entire independent-variable family globally smooth. Agreement
on a prescribed closed height interval and fast periodicity are retained.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiff_height_cutoff_smul (ρ : ℝ) (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχsupport : tsupport χ ⊆ Ioo (-ρ) ρ)
    (F : D × ℝ → G) (hF : ContDiffOn ℝ ∞ F {z | |z.2| < ρ}) :
    ContDiff ℝ ∞ (fun z : D × ℝ => χ z.2 • F z) := by
  have hU : IsOpen {z : D × ℝ | |z.2| < ρ} := isOpen_lt continuous_snd.abs continuous_const
  have hχheight : ContDiff ℝ ∞ (fun z : D × ℝ => χ z.2) := hχ.comp contDiff_snd
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : |z.2| < ρ
  · exact hχheight.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds hz))
  · have hnot : z.2 ∉ tsupport χ := fun hm => hz (abs_lt.mpr (hχsupport hm))
    have hW : IsOpen {w : D × ℝ | w.2 ∉ tsupport χ} :=
      (isClosed_tsupport χ).isOpen_compl.preimage continuous_snd
    have heq : (fun w : D × ℝ => χ w.2 • F w) =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [hW.mem_nhds hnot] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : D × ℝ => (0 : G)) z).congr_of_eventuallyEq heq

theorem exists_smooth_strip_localization {ι : Type} [Fintype ι]
    (ρ δ T : ℝ) (hδ : δ < ρ)
    (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → G)
    (hF : ContDiffOn ℝ ∞ F {z | |z.2| < ρ}) (hFp : IsFastPeriodicFamily T F) :
    ∃ H : (EuclideanSpace ℝ ι × ℝ) × ℝ → G,
      ContDiff ℝ ∞ H ∧ IsFastPeriodicFamily T H ∧
      ∀ x : EuclideanSpace ℝ ι, ∀ s h : ℝ, |h| ≤ δ → H ((x, s), h) = F ((x, s), h) := by
  have hsub : Icc (-δ) δ ⊆ Ioo (-ρ) ρ := by
    intro h hh
    exact abs_lt.mp (lt_of_le_of_lt (abs_le.mpr hh) hδ)
  obtain ⟨χ, V, hχ, hχc, hχsupport, hV, hIV, hVO, hχone, _⟩ :=
    Extension.exists_cutoff_one_near_compact (Icc (-δ) δ) (Ioo (-ρ) ρ)
      isCompact_Icc isOpen_Ioo hsub
  let H : (EuclideanSpace ℝ ι × ℝ) × ℝ → G := fun z => χ z.2 • F z
  have hH : ContDiff ℝ ∞ H := contDiff_height_cutoff_smul ρ χ hχ hχsupport F hF
  have hHp : IsFastPeriodicFamily T H := by
    intro h x s
    have hvalue : F ((x, s + T), h) = F ((x, s), h) := by convert! hFp h x s using 1
    change χ h • F ((x, s + T), h) = χ h • F ((x, s), h)
    rw [hvalue]
  refine ⟨H, hH, hHp, fun x s h hh => ?_⟩
  change χ h • F ((x, s), h) = _
  rw [hχone (hIV (abs_le.mp hh)), one_smul]

end

end WeightedCalderon.Profile
