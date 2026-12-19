module

public import CappedHalfPowerUniformBudget
public import FiniteH10Compactness
public import CappedOriginalInteriorGradient

/-!
# Actual strong L2 compactness of original-data half-power gradient fields

The fields and their native H10 graph bounds are constructed from the
literal weak capped equations. A genuine bounded-domain Rellich map gives
one increasing subsequence for every vector component. The original-data
constructor also retains the source trace, equation, uniform energy and
uniform essential interior gradient cap. This proves compactness of the
half-power fields; identification of a limit PDE is a separate step.
Author: Codex AI. Rellich attribution is in
FiniteH10Compactness.lean (PDEAtlas Apache-2.0 plus Mathlib).
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_native_halfpower_strong_subsequence {n : ℕ}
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
    ∃ (T : ℕ → Fin n → Wkp0SpaceOn n 1 2 V) (g : Fin n → DerivLp n 2 V) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ j, ∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n, baseCoordCLM (T j i) x =
        η x * (cappedGradientBase (ε j) (L j) (wkpGradientCLM (U j) x) ^ ((p - 2) / 4) • wkpGradientCLM (U j) x) i) ∧
      (∀ i, Tendsto (fun j => baseCoordCLM (T (φ j) i)) atTop (𝓝 (g i))) := by
  obtain ⟨C, hC, hfamily⟩ := exists_uniform_native_halfpower_H10_budget hΩ hΩb hV hVc hVΩ p hp b hb hbc η hη
  have hex j := hfamily E0 hE0 (ε j) (hε j) (L j) (hL j) (U j) (hweak j) (henergy j)
  choose T hbase hnorm using hex
  obtain ⟨g, φ, hφ, hlim⟩ := exists_common_L2_subsequence_of_H10_budget hV.measurableSet
    (hVc.isBounded.subset subset_closure) T (C * E0) (mul_nonneg hC hE0) hnorm
  exact ⟨T, g, φ, hφ, hbase, hlim⟩

theorem exists_original_data_halfpower_strong_subsequence {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {V : Set (Space n)} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ D.carrier)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (Space n)), ℝ)) (hη : tsupport η.toFun ⊆ V)
    (z : Space n) (R : ℝ) (hR : 0 < R) (hRV : closedBall z R ⊆ V)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j) :
    ∃ (G : WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (E N : ℝ)
      (U : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n)))
      (T : ℕ → Fin n → Wkp0SpaceOn n 1 2 V) (g : Fin n → DerivLp n 2 V) (φ : ℕ → ℕ),
      0 ≤ E ∧ 0 < N ∧ StrictMono φ ∧
      (wkpBaseCoordinateCLM G : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f ∧
      (wkpGradientCLM G : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f ∧
      (∀ j, U j - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space n)))) ∧
      (∀ j, ∀ v : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) v) (domainMeasure n D.carrier) ∧
        (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) v x ∂domainMeasure n D.carrier) = 0) ∧
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n D.carrier) ≤ E) ∧
      (∀ j, ∀ᵐ x ∂volume.restrict (ball z (R / 2)), ‖wkpGradientCLM (U j) x‖ ≤ N) ∧
      (∀ j, ∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n, baseCoordCLM (T j i) x =
        η x * (cappedGradientBase (ε j) (L j) (wkpGradientCLM (U j) x) ^ ((p - 2) / 4) • wkpGradientCLM (U j) x) i) ∧
      (∀ i, Tendsto (fun j => baseCoordCLM (T (φ j) i)) atTop (𝓝 (g i))) := by
  obtain ⟨G, E, N, hE, hN, hbase, hgrad, hfamily⟩ :=
    exists_original_data_capped_uniform_interior_gradient D hn p hp γ hγ f hf hV hVc hVΩ z R hR hRV
  have hex j := hfamily (ε j) (hε j) (hε1 j) (L j) (hL j)
  choose U htrace hweak hsize henergy hcap using hex
  obtain ⟨b, O, _, _, _, hb, hbc, hKO, hmatch, _, _, _, _⟩ := exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x)) =ᵐ[domainMeasure n D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  have hweakb j (v : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) v) (domainMeasure n D.carrier) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) v x ∂domainMeasure n D.carrier) = 0 := by
    obtain ⟨hi, hz⟩ := hweak j v
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) v =ᵐ[domainMeasure n D.carrier]
        nativeCappedFluxPair p γ (ε j) (L j) (U j) v := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans hz⟩
  obtain ⟨T, g, φ, hφ, hT, hlim⟩ := exists_native_halfpower_strong_subsequence D.carrier.isOpen D.bounded
    hV hVc hVΩ p hp b hb hbc η hη ε L hε (fun j => lt_of_lt_of_le zero_lt_one (hL j)) U hweakb E hE henergy
  exact ⟨G, E, N, U, T, g, φ, hE, hN, hφ, hbase, hgrad, htrace, hweak, henergy, hcap, hT, hlim⟩


end WeightedCalderon.CriticalRegularity
