module

public import GlobalHalfPowerMask
public import CappedHalfPowerAELimit

/-!
# One actual global a.e. half-power subsequence for the weak capped PDE

A single positive weighted mask has true uniformly bounded H10 product
graphs on the original domain. Genuine Rellich and vector L2 a.e. extraction
give one subsequence globally, and pointwise division by the proved positive
mask removes it on the whole open set. No countable a.e. diagonal or
postulated exhaustion compactness is used.
Author: Codex AI; reuse actual PDEAtlas Rellich and
Mathlib L2 convergence in measure through the checked companion modules.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_global_halfpower_ae_subsequence {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hL : ∀ j, 0 < L j)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ j, ∀ T : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure n Ω) = 0)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (henergy : ∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ AEStronglyMeasurable v (domainMeasure n Ω) ∧
      (∀ᵐ x ∂domainMeasure n Ω,
        Tendsto (fun j => cappedHalfPower p (ε (φ j)) (L (φ j)) (wkpGradientCLM (U (φ j)) x))
          atTop (𝓝 (v x))) := by
  obtain ⟨ζ, hζcont, hζpos, _, hmask⟩ :=
    exists_global_halfpower_compactness_mask hΩ hΩb hΩne p hp b hb hbc E0 hE0
  have hex j := hmask (ε j) (hε j) (L j) (hL j) (U j) (hweak j) (henergy j)
  choose T hTnorm hTbase using hex
  have hsum (j : ℕ) : (∑ i : Fin n, ‖T j i‖ ^ 2) ≤ 4 * (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) (hTnorm j i) 2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨g, φ, hφ, hlim⟩ := exists_common_L2_subsequence_of_H10_budget hΩ.measurableSet hΩb
    T (4 * (n : ℝ)) (by positivity) hsum
  let c (j : ℕ) (i : Fin n) : DerivLp n 2 Ω := baseCoordCLM (T (φ j) i)
  obtain ⟨σ, hσ, hae⟩ := exists_vector_ae_subsequence_of_component_L2_tendsto
    (domainMeasure n Ω) c g hlim
  let G := Lp.euclideanTuple g
  let v := fun x => (ζ x)⁻¹ • G x
  have hv : AEStronglyMeasurable v (domainMeasure n Ω) :=
    hζcont.measurable.inv.aestronglyMeasurable.smul (Lp.memLp G).aestronglyMeasurable
  have hrep j : ∀ᵐ x ∂domainMeasure n Ω, Lp.euclideanTuple (c (σ j)) x =
      ζ x • cappedHalfPower p (ε (φ (σ j))) (L (φ (σ j))) (wkpGradientCLM (U (φ (σ j))) x) := by
    filter_upwards [Lp.euclideanTuple_apply_ae (c (σ j)), hTbase (φ (σ j))] with x hx hbx
    apply PiLp.ext
    intro i
    change Lp.euclideanTuple (c (σ j)) x i = ζ x * _
    exact (hx i).trans (hbx i)
  refine ⟨v, φ ∘ σ, hφ.comp hσ, hv, ?_⟩
  filter_upwards [hae, ae_all_iff.mpr hrep, ae_restrict_mem hΩ.measurableSet] with x hx hrepX hxΩ
  have hζx : ζ x ≠ 0 := (hζpos x hxΩ).ne'
  have hh := hx.const_smul (ζ x)⁻¹
  simpa only [hrepX, smul_smul, inv_mul_cancel₀ hζx, one_smul, Function.comp_apply] using! hh


end WeightedCalderon.CriticalRegularity
