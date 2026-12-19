module

public import ScaledPhaseCalculus
public import WeakProblem
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Actual whole-space Sobolev rows from compact scaled derivative bounds

The Sobolev object is the PDEAtlas graph of the classical derivatives of the
actual smooth compact function. Its rows are genuine L² equivalence classes.
The constants below use only the fixed compact support and a uniform bound,
and never depend on the semiclassical parameter.

Reused with attribution: PDEAtlas Team, Apache-2.0, graph-space constructors
from commit `5667695a5658fd715b2b0066e961f33fe056b258`, selectively ported and
kernel-rechecked in this project. The L² estimate uses Mathlib's integral
inequality for bounded functions with support in a finite-measure set.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n k : ℕ}

theorem iteratedCoordinateDerivative_eq_atlas (w : List (Fin n)) (f : Space n → ℝ) :
    iteratedCoordinateDerivative w f = PDE.iteratedPartialDeriv w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [iteratedCoordinateDerivative, PDE.iteratedPartialDeriv, ih]
    funext x
    simp only [coordinateDerivative, PDE.partialDeriv, EuclideanSpace.basisFun_apply]

/-- The fixed support-volume factor in every L² estimate below. -/
def compactL2VolumeFactor (K : Set (Space n)) : ℝ :=
  ((volume K) ^ (1 / (2 : ℝ))).toReal

theorem compactL2VolumeFactor_nonneg (K : Set (Space n)) :
    0 ≤ compactL2VolumeFactor K := ENNReal.toReal_nonneg

theorem eLpNorm_two_toReal_le_of_compact_support_bound
    (K : Set (Space n)) (hK : IsCompact K) (f : Space n → ℝ)
    (hf : AEStronglyMeasurable f volume) (hs : Function.support f ⊆ K)
    (D : ℝ) (hD : 0 ≤ D) (hb : ∀ x, ‖f x‖ ≤ D) :
    (eLpNorm f 2 volume).toReal ≤ D * compactL2VolumeFactor K := by
  have hnorm := eLpNorm_sub_le_of_dist_bdd (μ := volume) (p := (2 : ℝ≥0∞))
    (by norm_num) hK.measurableSet.nullMeasurableSet hD
    (f := f) (g := fun _ => (0 : ℝ))
    (by simpa only [Pi.sub_def, sub_zero] using hf)
    (by simpa only [dist_zero_right] using hb) hs (by simp)
  simp only [Pi.sub_def, sub_zero] at hnorm
  have hfin : ENNReal.ofReal D * volume K ^ (1 / (2 : ℝ)) ≠ (⊤ : ℝ≥0∞) := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  have hreal := ENNReal.toReal_le_toReal ((lt_of_le_of_lt hnorm (lt_top_iff_ne_top.mpr hfin)).ne) hfin |>.mpr hnorm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD,
    ENNReal.toReal_ofNat, compactL2VolumeFactor] using hreal

/-- The literal sum of the L² norms of the scaled weak derivative rows. -/
def wholeScaledSobolevSum (h : ℝ)
    (u : WkpSpaceOn n k (2 : ℝ≥0∞) (Set.univ : Set (Space n))) : ℝ :=
  ∑ a : DerivIndex n k, |h| ^ a.toList.length *
    ‖(u : WkpAmbientOn n k (2 : ℝ≥0∞) (Set.univ : Set (Space n))) a‖

theorem wholeScaledSobolevSum_nonneg (h : ℝ)
    (u : WkpSpaceOn n k (2 : ℝ≥0∞) (Set.univ : Set (Space n))) :
    0 ≤ wholeScaledSobolevSum h u := by
  exact Finset.sum_nonneg fun a _ => mul_nonneg (pow_nonneg (abs_nonneg h) _) (norm_nonneg _)

/-- Build the actual whole-space H^k element and bound each scaled row and their
sum from classical derivative bounds on a fixed compact support. -/
theorem exists_wholeSobolev_scaled_rows_of_bound
    (K : Set (Space n)) (hK : IsCompact K) (f : Space n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) (h D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ a : DerivIndex n k, ∀ x,
      |h| ^ a.toList.length * |iteratedCoordinateDerivative a.toList f x| ≤ D) :
    ∃ u : WkpSpaceOn n k (2 : ℝ≥0∞) (Set.univ : Set (Space n)),
      (∀ a : DerivIndex n k,
        ((u : WkpAmbientOn n k (2 : ℝ≥0∞) (Set.univ : Set (Space n))) a : Space n → ℝ)
          =ᵐ[volume] iteratedCoordinateDerivative a.toList f) ∧
      (∀ a : DerivIndex n k, |h| ^ a.toList.length *
        ‖(u : WkpAmbientOn n k (2 : ℝ≥0∞) (Set.univ : Set (Space n))) a‖ ≤
          D * compactL2VolumeFactor K) ∧
      wholeScaledSobolevSum h u ≤
        (Fintype.card (DerivIndex n k) : ℝ) * D * compactL2VolumeFactor K := by
  classical
  have hcs : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f := hf.of_le (by exact_mod_cast le_top)
  let u := mkWkpSpaceOnOfContDiff (n := n) (k := k) (p := (2 : ℝ≥0∞))
    (Ω := (Set.univ : Set (Space n))) f hf' hcs
  have hrows (a : DerivIndex n k) :
      ((u : WkpAmbientOn n k (2 : ℝ≥0∞) (Set.univ : Set (Space n))) a : Space n → ℝ)
        =ᵐ[volume] iteratedCoordinateDerivative a.toList f := by
    simpa only [iteratedCoordinateDerivative_eq_atlas, SobolevSpace.domainMeasure,
      Measure.restrict_univ] using
      mkWkpSpaceOnOfContDiff_apply_ae (n := n) (k := k) (p := (2 : ℝ≥0∞))
        (Ω := (Set.univ : Set (Space n))) f hf' hcs a
  have hrowBound (a : DerivIndex n k) : |h| ^ a.toList.length *
      ‖(u : WkpAmbientOn n k (2 : ℝ≥0∞) (Set.univ : Set (Space n))) a‖ ≤
        D * compactL2VolumeFactor K := by
    let g : Space n → ℝ := fun x => |h| ^ a.toList.length *
      PDE.iteratedPartialDeriv a.toList f x
    have hg : Continuous g := continuous_const.mul
      (PDE.contDiff_top_iteratedPartialDeriv hf' a.toList).continuous
    have hgs : Function.support g ⊆ K := by
      intro x hx
      by_contra hxK
      have hxnot : x ∉ tsupport f := fun hx' => hxK (hs hx')
      have hz : f =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hd := (iteratedCoordinateDerivative_congr_of_eventuallyEq a.toList _ _ x hz).eq_of_nhds
      simp only [iteratedCoordinateDerivative_eq_atlas] at hd
      have hzD : PDE.iteratedPartialDeriv a.toList (fun _ : Space n => (0 : ℝ)) x = 0 :=
        PDE.iteratedPartialDeriv_zero a.toList x
      have hzero : g x = 0 := by
        simp only [g, hd, hzD, mul_zero]
      exact hx hzero
    have hgBound : ∀ x, ‖g x‖ ≤ D := by
      intro x
      simpa only [g, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
        ← iteratedCoordinateDerivative_eq_atlas] using hb a x
    have he := eLpNorm_two_toReal_le_of_compact_support_bound K hK g
      hg.aestronglyMeasurable hgs D hD hgBound
    rw [norm_mkWkpSpaceOnOfContDiff_coordinate_eq_eLpNorm_toReal f hf' hcs a]
    have heq : g = (|h| ^ a.toList.length) • PDE.iteratedPartialDeriv a.toList f := rfl
    rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul] at he
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_univ, toReal_enorm, Real.norm_eq_abs, abs_pow, abs_abs] using he
  refine ⟨u, hrows, hrowBound, ?_⟩
  calc
    wholeScaledSobolevSum h u ≤ ∑ _a : DerivIndex n k, D * compactL2VolumeFactor K :=
      Finset.sum_le_sum fun a _ => hrowBound a
    _ = (Fintype.card (DerivIndex n k) : ℝ) * D * compactL2VolumeFactor K := by simp [mul_assoc]

end WeightedCalderon.Profile
