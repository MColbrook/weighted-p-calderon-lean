module
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.Pointwise
import Mathlib.Tactic

/-!
Actual average comparison and construction of a limit on nested finite cells.
The integral comparison is adapted with attribution from the private lemma in
PDEAtlas Campanato/Averages.lean (Apache 2.0, PDEAtlas Team). Mathlib's geometric
Cauchy criterion and completeness construct the scalar limit, even on a
measure-zero boundary centre; no differentiation-limit hypothesis is used.
The measure, cells, finite positive volumes, nesting and doubling are explicit
at this general level. Physical halfballs will discharge these from geometry.
Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem actual_nested_average_integral_comparison
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {s t : Set X}
    (hs : 0 < μ.real s) (ht : μ t ≠ ∞) (hst : s ⊆ t)
    {f : X → ℝ} (hf : IntegrableOn f t μ) (c : ℝ) :
    μ.real s*‖(⨍ x in s,f x ∂μ)-c‖ ≤ ∫ x in t,‖f x-c‖ ∂μ := by
  have hsfinite : μ s ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono hst) ht.lt_top).ne
  have hsnonzero : μ s ≠ 0 := by
    intro h
    simp [measureReal_def,h] at hs
  have hint : IntegrableOn (fun x => f x-c) t μ :=
    hf.sub (integrableOn_const ht)
  have hav : (⨍ x in s,f x ∂μ)-c=⨍ x in s,f x-c ∂μ := by
    rw [average_fun_sub (hf.mono_set hst) (integrableOn_const hsfinite),
      setAverage_const hsnonzero hsfinite]
  rw [hav,setAverage_eq,smul_eq_mul,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hs.le),← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set hint.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall hst))

theorem exists_actual_nested_average_limit
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : ℕ → Set X) (f : X → ℝ)
    (hpos : ∀ j,0 < μ.real (s j)) (hfinite : ∀ j,μ (s j) ≠ ∞)
    (hnest : ∀ j,s (j+1) ⊆ s j) (hf : ∀ j,IntegrableOn f (s j) μ)
    (D C θ : ℝ) (hD : 0 ≤ D) (hθ : θ < 1)
    (hRatio : ∀ j,μ.real (s j) ≤ D*μ.real (s (j+1)))
    (hOsc : ∀ j,(⨍ x in s j,‖f x-⨍ y in s j,f y ∂μ‖ ∂μ) ≤ C*θ^j) :
    ∃ c : ℝ,Tendsto (fun j => ⨍ x in s j,f x ∂μ) atTop (𝓝 c) ∧
      ∀ j,‖c-⨍ x in s j,f x ∂μ‖ ≤ (D*C)*θ^j/(1-θ) := by
  let v (j : ℕ) := ⨍ x in s j,f x ∂μ
  have hstep (j : ℕ) : dist (v j) (v (j+1)) ≤ (D*C)*θ^j := by
    have hh := actual_nested_average_integral_comparison
      μ (hpos (j+1)) (hfinite j) (hnest j) (hf j) (v j)
    have hav :
        (∫ x in s j,‖f x-v j‖ ∂μ) =
          μ.real (s j)*(⨍ x in s j,‖f x-v j‖ ∂μ) :=
      (measure_smul_setAverage (μ := μ) (fun x => ‖f x-v j‖) (hfinite j)).symm
    rw [hav] at hh
    have hNN : 0 ≤ ⨍ x in s j,‖f x-v j‖ ∂μ := by
      rw [setAverage_eq,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (integral_nonneg fun _ => norm_nonneg _)
    have hb : μ.real (s (j+1))*‖v (j+1)-v j‖ ≤
        μ.real (s (j+1))*((D*C)*θ^j) := by
      calc
        _ ≤ μ.real (s j)*(⨍ x in s j,‖f x-v j‖ ∂μ) := hh
        _ ≤ (D*μ.real (s (j+1)))*(⨍ x in s j,‖f x-v j‖ ∂μ) :=
          mul_le_mul_of_nonneg_right (hRatio j) hNN
        _ ≤ (D*μ.real (s (j+1)))*(C*θ^j) :=
          mul_le_mul_of_nonneg_left (hOsc j) (mul_nonneg hD (hpos (j+1)).le)
        _ = _ := by ring
    have hn : ‖v (j+1)-v j‖ ≤ (D*C)*θ^j :=
      (mul_le_mul_iff_right₀ (hpos (j+1))).mp
        (by simpa only [mul_comm] using hb)
    simpa only [dist_eq_norm,norm_sub_rev] using hn
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric θ (D*C) hθ hstep)
  refine ⟨c,hc,?_⟩
  intro j
  have hh := dist_le_of_le_geometric_of_tendsto θ (D*C) hθ hstep hc j
  simpa only [dist_eq_norm,norm_sub_rev] using hh

end WeightedCalderon.CriticalRegularity
