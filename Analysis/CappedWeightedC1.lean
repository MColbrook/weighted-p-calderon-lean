module

public import CappedWeightedHolderGradient
public import PDE.Elliptic.Regularity.Interior.Schauder.Reconstruction.HigherOrder

/-!
# Genuine local C1 representatives of the weighted capped weak solution

This constructs the scalar representative from the actual native weak
state, and reconstructs its Frechet derivative from the actual Holder
weak-gradient representatives. It reuses PDEAtlas Team's proved local
bounded-gradient mollification and weak-to-classical reconstruction,
Apache-2.0, immutable commit 5667695a5658fd715b2b0066e961f33fe056b258.
The scalar is not assumed continuous, and no smooth minimizer certificate
is supplied. The actual Holder exponent still depends on fixed epsilon/L
ellipticity. No original critical-gradient or boundary continuity follows
from this result alone.
New weighted-source assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_actual_weighted_capped_C1_representative {n : ℕ} (hn : 0 < n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ w : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω) = 0)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (henergy : (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0) :
    ∃ β : NNReal, 0 < β ∧ β < 1 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → ball z R ⊆ V →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        Continuous v ∧ Continuous G ∧ ContDiffOn ℝ 1 v (ball z (R/256)) ∧
        v =ᵐ[volume.restrict (ball z (R/256))] wkpBaseCoordinateCLM U ∧
        G =ᵐ[volume.restrict (ball z (R/256))] wkpGradientCLM U ∧
        (∀ x ∈ ball z (R/256), HasFDerivAt v (innerSL ℝ (G x)) x) ∧
        ∀ i : Fin n, ∃ K : NNReal, HolderOnWith K β (fun x => G x i) (ball z (R/256)) := by
  obtain ⟨β,hβ,hβ1,hgrad⟩ := exists_actual_weighted_capped_holder_gradient hn
    hΩ hΩb hΩne hV hVc hVΩ p ε L hp hε hε1 hL b hb hbc U hweak E0 hE0 henergy
  refine ⟨β,hβ,hβ1,?_⟩
  intro z R hR hball
  choose g K hg hgh hga using hgrad z R hR hball
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (fun i => g i x)
  have hG : Continuous G := by fun_prop
  have hGcoord (i : Fin n) : (fun x => G x i) =ᵐ[volume.restrict (ball z (R/64))]
      wkpCoordinateCLM (singleDerivIndex n i) U := by simpa only [G,PiLp.toLp_apply] using hga i
  have hsmall : ball z (R/64) ⊆ Ω :=
    ((ball_subset_ball (by linarith : R/64 ≤ R)).trans hball).trans (subset_closure.trans hVΩ)
  obtain ⟨v,hv,hvC,hva,hvd⟩ := exists_contDiffOn_representative_of_wkpCoordinate_ae_eq
    0 U hG (by positivity : 0 < R/64) hsmall (contDiffOn_zero.mpr hG.continuousOn) hGcoord
  rw [show R/64/4 = R/256 by ring] at hvC hva hvd
  refine ⟨v,G,hv,hG,by simpa using hvC,hva,?_,hvd,?_⟩
  · have hsmall64 : ball z (R/256) ⊆ ball z (R/64) := ball_subset_ball (by linarith)
    filter_upwards [(ae_all_iff.mpr hGcoord).filter_mono (ae_mono (Measure.restrict_mono hsmall64 le_rfl)),
      (wkpGradientCLM_apply_ae U).filter_mono (ae_mono (domainMeasure_le
        (hsmall64.trans hsmall)))] with x hx hrow
    exact PiLp.ext (fun i => (hx i).trans (hrow i).symm)
  · intro i
    refine ⟨K i,?_⟩
    exact (hgh i).mono (ball_subset_ball (by linarith))


end WeightedCalderon.CriticalRegularity
