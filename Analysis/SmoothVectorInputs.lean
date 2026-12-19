module

public import ActualSmoothGraphRows
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Smooth compact vector inputs with the manuscript's actual Euclidean norms

The pointwise vector is the Euclidean vector of scalar test components.
Its Sobolev norm is the Hilbert product of the actual scalar Hm graphs.
Every component is controlled by these genuine vector norms.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions

noncomputable section

variable {n l : ℕ}

abbrev CompactScalar (n : ℕ) := 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ)

def smoothVectorValue (f : Fin l → CompactScalar n) (x : ℝ^n) : ℝ^l :=
  WithLp.toLp 2 (fun i => f i x)

theorem smoothVectorValue_contDiff (f : Fin l → CompactScalar n) :
    ContDiff ℝ ∞ (smoothVectorValue f) := by
  apply (contDiff_piLp (p := (2 : ℝ≥0∞))).mpr
  intro i
  exact (f i).contDiff

theorem smoothVectorValue_hasCompactSupport (f : Fin l → CompactScalar n) :
    HasCompactSupport (smoothVectorValue f) := by
  let K : Set (ℝ^n) := ⋃ i : Fin l, tsupport (f i : ℝ^n → ℝ)
  have hK : IsCompact K := isCompact_iUnion (fun i => (f i).hasCompactSupport)
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hxK
  apply hx
  apply PiLp.ext
  intro i
  change f i x = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hxK (mem_iUnion_of_mem i h))

theorem smoothVectorValue_memLp (f : Fin l → CompactScalar n) (p : ℝ≥0∞) :
    MemLp (smoothVectorValue f) p volume :=
  (smoothVectorValue_contDiff f).continuous.memLp_of_hasCompactSupport
    (smoothVectorValue_hasCompactSupport f)

def smoothVectorSobolev (m : ℕ) (f : Fin l → CompactScalar n) :
    WithLp (2 : ℝ≥0∞) (Fin l → WkpSpaceOn n m 2 univ) :=
  WithLp.toLp 2 (fun i =>
    globalTestFunctionToWkpOn (n := n) (k := m) (p := (2 : ℝ≥0∞)) (Ω := univ) (f i))

def smoothVectorSobolevNorm (m : ℕ) (f : Fin l → CompactScalar n) : ℝ :=
  ‖smoothVectorSobolev m f‖

theorem smoothVectorSobolev_component_norm_le
    (m : ℕ) (f : Fin l → CompactScalar n) (i : Fin l) :
    ‖globalTestFunctionToWkpOn (n := n) (k := m) (p := (2 : ℝ≥0∞)) (Ω := univ) (f i)‖ ≤
      smoothVectorSobolevNorm m f :=
  PiLp.norm_apply_le (smoothVectorSobolev m f) i

theorem lpNorm_euclidean_component_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ^l) (hf : MemLp f ∞ μ) (i : Fin l) :
    lpNorm (fun x => f x i) ∞ μ ≤ lpNorm f ∞ μ := by
  have hcomp : AEStronglyMeasurable (fun x => f x i) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have he : eLpNorm (fun x => f x i) ∞ μ ≤ eLpNorm f ∞ μ :=
    eLpNorm_mono_ae hcomp (Filter.Eventually.of_forall
      (fun x => PiLp.norm_apply_le (f x) i))
  simpa only [toReal_eLpNorm] using ENNReal.toReal_mono hf.eLpNorm_ne_top he

theorem smoothVectorValue_component_lpNorm_le
    (f : Fin l → CompactScalar n) (i : Fin l) :
    lpNorm (f i) ∞ volume ≤ lpNorm (smoothVectorValue f) ∞ volume :=
  lpNorm_euclidean_component_le _ (smoothVectorValue_memLp f ∞) i


end

end WeightedCalderon.Nonlinear
