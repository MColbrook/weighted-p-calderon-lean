module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.CompactOpen

/-!
# An exact L2 bound for a compact continuous family integrated over [0,1]

The integral is first formed in the continuous-function Banach space
and then mapped by the genuine bounded inclusion into L2. Pointwise
evaluation and the L2 inclusion commute with that integral. Thus the
constant is one and no support-volume factor enters the bound.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem norm_continuousMap_toLp_two (f : C(X,ℝ)) :
    ‖ContinuousMap.toLp (E := ℝ) (2 : ℝ≥0∞) μ ℝ f‖ = lpNorm f 2 μ := by
  rw [Lp.norm_def, ← toReal_eLpNorm]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) f))

theorem memLp_intervalIntegral_compact_family_and_norm_bound
    (F : ℝ → C(X,ℝ)) (hF : Continuous F)
    (B : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, lpNorm (F t) 2 μ ≤ B) :
    MemLp (fun x => ∫ t in (0 : ℝ)..1, F t x) 2 μ ∧
      lpNorm (fun x => ∫ t in (0 : ℝ)..1, F t x) 2 μ ≤ B := by
  let L : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hi : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable _ _
  let G : C(X,ℝ) := ∫ t in (0 : ℝ)..1, F t
  have heq : (fun x => ∫ t in (0 : ℝ)..1, F t x) = (G : X → ℝ) := by
    funext x
    exact (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm hi
  rw [heq]
  have hae : (L G : X → ℝ) =ᵐ[μ] (G : X → ℝ) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) G
  refine ⟨(Lp.memLp (L G)).ae_eq hae, ?_⟩
  rw [← norm_continuousMap_toLp_two]
  change ‖L G‖ ≤ B
  rw [show L G = ∫ t in (0 : ℝ)..1, L (F t) from
    (L.intervalIntegral_comp_comm hi).symm]
  have hb : ∀ t ∈ Ι (0 : ℝ) 1, ‖L (F t)‖ ≤ B := by
    intro t ht
    rw [norm_continuousMap_toLp_two]
    apply hbound t
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb


end

end WeightedCalderon.Nonlinear
