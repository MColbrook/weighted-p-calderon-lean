module

public import FluxDerivative
public import SourceExtension

/-!
# A genuine global smooth regularization of the nonlinear flux

Only a neighbourhood of zero is changed. Outside any prescribed positive
radius, this globally smooth function is exactly the original nonlinear
flux. On the strict exterior its actual Fréchet derivative is exactly the
original tensor. The cutoff and all agreement statements are proved,
rather than postulated as a smoothness bridge for Taylor remainders.
-/

@[expose] public section

namespace WeightedCalderon.Approximation

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cutoffFlux (p : ℝ) (χ : E → ℝ) (a : E) : E :=
  (1 - χ a) • flux p 1 a

theorem cutoffFlux_contDiff (p : ℝ) (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (V : Set E) (hV : IsOpen V) (h0V : (0 : E) ∈ V) (hχone : EqOn χ (fun _ => 1) V) :
    ContDiff ℝ ∞ (cutoffFlux p χ) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  by_cases ha : a = 0
  · subst a
    have hzero : cutoffFlux p χ =ᶠ[𝓝 (0 : E)] fun _ => 0 := by
      filter_upwards [hV.mem_nhds h0V] with y hy
      simp only [cutoffFlux, hχone hy, sub_self, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : E)) 0)
      |>.congr_of_eventuallyEq hzero
  · exact (contDiffAt_const.sub hχ.contDiffAt).smul (contDiffAt_flux p 1 a ha)

/-- A globally smooth flux agreeing with the actual p-flux outside the
chosen radius, with the actual derivative tensor on its strict exterior. -/
theorem exists_smooth_flux_regularization [FiniteDimensional ℝ E] (p c : ℝ) (hc : 0 < c) :
    ∃ J : E → E, ContDiff ℝ ∞ J ∧
      (∀ a, c ≤ ‖a‖ → J a = flux p 1 a) ∧
      (∀ a, c < ‖a‖ → fderiv ℝ J a = fluxDerivative p 1 a) := by
  obtain ⟨χ, V, hχ, _, hχball, hV, h0V, _, hχone, _⟩ :=
    Extension.exists_cutoff_one_near_compact ({0} : Set E) (Metric.ball 0 c)
      isCompact_singleton Metric.isOpen_ball (by simpa using hc)
  let J : E → E := cutoffFlux p χ
  have hJ : ContDiff ℝ ∞ J := cutoffFlux_contDiff p χ hχ V hV (h0V (mem_singleton 0)) hχone
  have hagree : ∀ a, c ≤ ‖a‖ → J a = flux p 1 a := by
    intro a ha
    have hout : a ∉ tsupport χ := by
      intro hin
      have hball := hχball hin
      have hlt : ‖a‖ < c := by simpa only [Metric.mem_ball, dist_zero_right] using hball
      exact (not_lt_of_ge ha) hlt
    dsimp only [J, cutoffFlux]
    rw [image_eq_zero_of_notMem_tsupport hout, sub_zero, one_smul]
  refine ⟨J, hJ, hagree, fun a ha => ?_⟩
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hc ha))
  have heq : J =ᶠ[𝓝 a] flux p 1 := by
    filter_upwards [continuous_norm.isOpen_preimage (Ioi c) isOpen_Ioi |>.mem_nhds ha] with y hy
    exact hagree y (le_of_lt hy)
  rw [heq.fderiv_eq, fderiv_flux p 1 a hne]

end

end WeightedCalderon.Approximation
