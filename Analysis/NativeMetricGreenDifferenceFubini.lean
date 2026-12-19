module

public import NativeMetricGreenDifferenceCommutator
public import Mathlib.MeasureTheory.Integral.Prod

/-! Actual compact-annulus/source Fubini for the genuine metric commutator.
Joint continuity on the TWO actual compact carriers proves product
integrability; the iterated integral equality is the Bochner Fubini theorem.
No integrability, exchange-of-integrals or smoothing certificate is an input.
Codex AI, with attributed Mathlib measure calculus. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifference_commutator_compact_Fubini
    (U V K H : Set E) (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsCompact K) (hH : IsCompact H) (hKU : K ⊆ U) (hHV : H ⊆ V)
    (a : E → Mat n) (ha : ContDiffOn ℝ ∞ a U)
    (χ : E → ℝ) (hχ : ContDiffOn ℝ ∞ χ U)
    (L : E × E → ℝ) (hL : ContDiffOn ℝ ∞ L (U ×ˢ V))
    (A ρ f : E → ℝ) (hA : ContinuousOn A U)
    (hρ : ContinuousOn ρ V) (hf : ContinuousOn f V) :
    Integrable
      (fun p : E × E => A p.1*((ρ p.2*f p.2)*
        greenSourceCutoffError a χ (fun x => L (x,p.2)) p.1))
      (((volume : Measure E).restrict K).prod ((volume : Measure E).restrict H)) ∧
    (∫ z in K,A z*(∫ y in H,(ρ y*f y)*greenSourceCutoffError a χ (fun x => L (x,y)) z)) =
      ∫ y in H,(ρ y*f y)*(∫ z in K,A z*greenSourceCutoffError a χ (fun x => L (x,y)) z) := by
  have herr := nativeMetricGreenDifference_cutoff_error_joint_smooth U V hU hV a ha χ hχ L hL
  have hAc : ContinuousOn (fun p : E × E => A p.1) (U ×ˢ V) :=
    hA.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hρfc : ContinuousOn (fun p : E × E => ρ p.2*f p.2) (U ×ˢ V) :=
    (hρ.mul hf).comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hc := hAc.mul (hρfc.mul herr.continuousOn)
  have hI : Integrable
      (fun p : E × E => A p.1*((ρ p.2*f p.2)*
        greenSourceCutoffError a χ (fun x => L (x,p.2)) p.1))
      (((volume : Measure E).restrict K).prod ((volume : Measure E).restrict H)) := by
    rw [Measure.prod_restrict]
    exact (hc.mono (Set.prod_mono hKU hHV)).integrableOn_compact (hK.prod hH)
  refine ⟨hI,?_⟩
  calc
    _ = ∫ z in K,∫ y in H,A z*((ρ y*f y)*greenSourceCutoffError a χ (fun x => L (x,y)) z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [integral_const_mul]
    _ = ∫ y in H,∫ z in K,A z*((ρ y*f y)*greenSourceCutoffError a χ (fun x => L (x,y)) z) :=
      integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring

end WeightedCalderon.DistributionRegularity
end
