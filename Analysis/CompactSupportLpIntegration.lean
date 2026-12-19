module

public import CompactLpIntegration
public import SpatialParameterIntegrals
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Exact whole-space L2 integration with one common compact support

Restriction to a compact subtype preserves the actual whole-space L2
norm of a supported function. The compact continuous-family theorem
then integrates the norm bound with constant one. All measure changes,
pointwise integrals and L2 membership are proved.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open WeightedCalderon.Parametric
open scoped ENNReal Sobolev ContDiff Interval

noncomputable section

variable {n : ℕ}

def compactSubtypeMeasure (K : Set (ℝ^n)) : Measure K :=
  (volume.restrict K).comap Subtype.val

theorem lpNorm_compact_subtype_eq_whole
    (K : Set (ℝ^n)) (hK : IsCompact K)
    (f : ℝ^n → ℝ) (hf : Continuous f) (hz : ∀ x ∉ K, f x = 0) :
    lpNorm (fun x : K => f x) 2 (compactSubtypeMeasure K) = lpNorm f 2 volume := by
  have hp : MeasurePreserving (Subtype.val : K → ℝ^n)
      (compactSubtypeMeasure K) (volume.restrict K) := by
    simpa only [compactSubtypeMeasure, Measure.restrict_restrict hK.measurableSet,
      inter_self] using
      (measurePreserving_subtype_coe (μa := volume.restrict K) hK.measurableSet)
  have he := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
    hf.aestronglyMeasurable.restrict hp
  have hi : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, hz x hx]
  have hr : eLpNorm f 2 (volume.restrict K) = eLpNorm f 2 volume := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet, hi]
  simpa only [Function.comp_def, toReal_eLpNorm] using congrArg ENNReal.toReal (he.trans hr)

theorem memLp_intervalIntegral_common_compact_and_norm_bound
    (F : (ℝ^n) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (K : Set (ℝ^n)) (hK : IsCompact K)
    (hz : ∀ t : ℝ, ∀ x ∉ K, F (x,t) = 0)
    (B : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      lpNorm (fun x => F (x,t)) 2 volume ≤ B) :
    MemLp (fun x => ∫ t in (0 : ℝ)..1, F (x,t)) 2 volume ∧
      lpNorm (fun x => ∫ t in (0 : ℝ)..1, F (x,t)) 2 volume ≤ B := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  letI : IsFiniteMeasure (compactSubtypeMeasure K) := by
    unfold compactSubtypeMeasure
    infer_instance
  let H : ℝ → C(K,ℝ) := fun t =>
    ⟨fun x => F ((x : ℝ^n),t),
      hF.continuous.comp (continuous_subtype_val.prodMk continuous_const)⟩
  have hH : Continuous H := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hF.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have hHnorm (t : ℝ) : lpNorm (H t) 2 (compactSubtypeMeasure K) =
      lpNorm (fun x => F (x,t)) 2 volume :=
    lpNorm_compact_subtype_eq_whole K hK _
      (hF.continuous.comp (continuous_id.prodMk continuous_const)) (hz t)
  obtain ⟨_,hn⟩ := memLp_intervalIntegral_compact_family_and_norm_bound
    (μ := compactSubtypeMeasure K) H hH B (fun t ht => by rw [hHnorm]; exact hbound t ht)
  let g : ℝ^n → ℝ := fun x => ∫ t in (0 : ℝ)..1, F (x,t)
  have hg : Continuous g := (contDiff_intervalIntegral F hF 0 1).continuous
  have hgz (x : ℝ^n) (hx : x ∉ K) : g x = 0 := by
    have heq : (fun t => F (x,t)) = 0 := funext (fun t => hz t x hx)
    change (∫ t in (0 : ℝ)..1, (fun t => F (x,t)) t) = 0
    rw [heq]
    change (∫ t in (0 : ℝ)..1, (0 : ℝ)) = 0
    exact intervalIntegral.integral_zero
  have hgsupp : Function.support g ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (hgz x hxK)
  have hgc : HasCompactSupport g :=
    hK.of_isClosed_subset (isClosed_tsupport g) (closure_minimal hgsupp hK.isClosed)
  refine ⟨hg.memLp_of_hasCompactSupport hgc, ?_⟩
  rw [← lpNorm_compact_subtype_eq_whole K hK g hg hgz]
  exact hn


end

end WeightedCalderon.Nonlinear
