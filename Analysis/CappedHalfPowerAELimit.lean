module

public import CappedHalfPowerCompactness
public import PDE.Analysis.MeasureTheory.Lp.EuclideanCoordinates
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Genuine a.e. subsequence for the weak-PDE half-power gradient fields

Strong component L2 compactness is assembled by the actual Euclidean L2
continuous linear map. Mathlib convergence in measure then supplies one
true almost-everywhere convergent vector subsequence. All representative
identities hold simultaneously on a countable full-measure set.
Author: Codex AI; reuse PDEAtlas/Mathlib as imported.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_vector_ae_subsequence_of_component_L2_tendsto
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {n : ℕ}
    (c : ℕ → Fin n → Lp ℝ 2 μ) (g : Fin n → Lp ℝ 2 μ)
    (hlim : ∀ i, Tendsto (fun j => c j i) atTop (𝓝 (g i))) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun j => Lp.euclideanTuple (c (φ j)) x) atTop (𝓝 (Lp.euclideanTuple g x)) := by
  have ht : Tendsto (fun j => Lp.euclideanTuple (c j)) atTop (𝓝 (Lp.euclideanTuple g)) := by
    exact Lp.euclideanTuple.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hlim)
  exact (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae

theorem exists_native_halfpower_ae_subsequence {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hη : tsupport η.toFun ⊆ V)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hL : ∀ j, 0 < L j)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ j, ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) v) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) v x ∂domainMeasure n Ω) = 0)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (henergy : ∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0) :
    ∃ (G : Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n V)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ᵐ x ∂domainMeasure n V, Tendsto (fun j =>
        η x • (cappedGradientBase (ε (φ j)) (L (φ j)) (wkpGradientCLM (U (φ j)) x) ^ ((p - 2) / 4) •
          wkpGradientCLM (U (φ j)) x)) atTop (𝓝 (G x))) := by
  obtain ⟨T, g, φ, hφ, hbase, hlim⟩ := exists_native_halfpower_strong_subsequence
    hΩ hΩb hV hVc hVΩ p hp b hb hbc η hη ε L hε hL U hweak E0 hE0 henergy
  let c (j : ℕ) (i : Fin n) : DerivLp n 2 V := baseCoordCLM (T (φ j) i)
  obtain ⟨σ, hσ, hae⟩ := exists_vector_ae_subsequence_of_component_L2_tendsto
    (domainMeasure n V) c g hlim
  refine ⟨Lp.euclideanTuple g, φ ∘ σ, hφ.comp hσ, ?_⟩
  have hrep : ∀ j, ∀ᵐ x ∂domainMeasure n V,
      Lp.euclideanTuple (c (σ j)) x = η x •
        (cappedGradientBase (ε (φ (σ j))) (L (φ (σ j))) (wkpGradientCLM (U (φ (σ j))) x) ^ ((p - 2) / 4) •
          wkpGradientCLM (U (φ (σ j))) x) := by
    intro j
    filter_upwards [Lp.euclideanTuple_apply_ae (c (σ j)), hbase (φ (σ j))] with x hx hbx
    apply PiLp.ext
    intro i
    change Lp.euclideanTuple (c (σ j)) x i = η x * _
    exact (hx i).trans (hbx i)
  filter_upwards [hae, ae_all_iff.mpr hrep] with x hx hrepX
  simpa only [Function.comp_apply, hrepX] using! hx


end WeightedCalderon.CriticalRegularity
