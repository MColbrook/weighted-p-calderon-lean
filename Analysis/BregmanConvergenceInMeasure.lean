module

public import SeparatedBregmanCoercivity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A true finite-measure consequence of the actual all-p Bregman error.
Only the REFERENCE gradient is bounded; perturbed gradients are unbounded.
A proved positive gap on each separation set and actual Chebyshev give the
measure estimate, then genuine convergence in measure follows.
Integrability/error convergence are explicit inputs to this generic lemma;
the actual weak-solution coefficient theorem supplies them in applications.
Author: Codex AI primary Codex AI. Mathlib finite-measure/Markov tools reused. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {X E ι : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem measureReal_separation_le_bregman_error
    (μ : Measure X) [IsFiniteMeasure μ]
    (p c ε N : ℝ) (hp : 1 < p) (hc : 0 < c) (hε : 0 < ε) (hN : 0 ≤ N)
    (γ : X → ℝ) (g h : X → E)
    (hγ : ∀ᵐ x ∂μ,c ≤ γ x) (hg : ∀ᵐ x ∂μ,‖g x‖ ≤ N)
    (hi : Integrable (fun x => bregmanGap p (γ x) (h x) (g x)) μ) :
    μ.real {x | ε ≤ ‖h x-g x‖} ≤
      (∫ x, bregmanGap p (γ x) (h x) (g x) ∂μ) /
        (c*separatedBregmanConstant p ε N) := by
  let t : ℝ := c*separatedBregmanConstant p ε N
  have ht : 0 < t := mul_pos hc (separatedBregmanConstant_pos p ε N hp hε hN)
  have hn : 0 ≤ᵐ[μ] (fun x => bregmanGap p (γ x) (h x) (g x)) := by
    filter_upwards [hγ] with x hx
    exact bregmanGap_nonneg p (γ x) hp (lt_of_lt_of_le hc hx) (h x) (g x)
  have hsubset : {x | ε ≤ ‖h x-g x‖} ≤ᵐ[μ]
      {x | t ≤ bregmanGap p (γ x) (h x) (g x)} := by
    filter_upwards [hγ,hg] with x hx hgx hsep
    have hh := bregman_lower_of_separated_bounded_reference p ε N hp hε hN
      (h x) (g x) hgx hsep
    calc
      t ≤ c*bregman p (h x) (g x) := mul_le_mul_of_nonneg_left hh hc.le
      _ ≤ γ x*bregman p (h x) (g x) :=
        mul_le_mul_of_nonneg_right hx (bregman_nonneg p hp (h x) (g x))
      _ = _ := (bregmanGap_eq_mul_bregman p (γ x) (h x) (g x)).symm
  have hmeasure : μ.real {x | ε ≤ ‖h x-g x‖} ≤
      μ.real {x | t ≤ bregmanGap p (γ x) (h x) (g x)} := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsubset)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hn hi t
  have hbound := (mul_le_mul_of_nonneg_left hmeasure ht.le).trans hmarkov
  apply (le_div_iff₀ ht).mpr
  nlinarith only [hbound]

theorem tendstoInMeasure_of_integral_bregman_error
    (μ : Measure X) [IsFiniteMeasure μ]
    (p c N : ℝ) (hp : 1 < p) (hc : 0 < c) (hN : 0 ≤ N)
    (γ : X → ℝ) (g : X → E) (H : ι → X → E) (l : Filter ι)
    (hγ : ∀ᵐ x ∂μ,c ≤ γ x) (hg : ∀ᵐ x ∂μ,‖g x‖ ≤ N)
    (hi : ∀ i,Integrable (fun x => bregmanGap p (γ x) (H i x) (g x)) μ)
    (herr : Tendsto (fun i => ∫ x, bregmanGap p (γ x) (H i x) (g x) ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ H l g := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hupper (i : ι) := measureReal_separation_le_bregman_error
    μ p c ε N hp hc hε hN γ g (H i) hγ hg (hi i)
  have ht := herr.div_const (c*separatedBregmanConstant p ε N)
  simp only [zero_div] at ht
  exact squeeze_zero (fun i => measureReal_nonneg) hupper ht

end WeightedCalderon
end
