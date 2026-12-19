module

public import CappedWeightedH2
public import PDE.Spaces.Sobolev.Localization.Cutoff.HigherOrderExtension

/-!
# Actual fixed-cap interior cutoff H2 of any given weighted H1 state

The genuine interior H2 theorem is applied on an actually constructed
compactly contained neighborhood of the true cutoff support.  The actual
higher-order cutoff extension constructs an H2 graph on the full physical
domain, with literal base cutoff*original state.  No H2 unknown, derivative
or extension certificate is assumed.  Constants remain fixed-cap dependent.
Author: Codex AI.  Reuse: attributed PDEAtlas Team
Apache-2.0 actual interior gradient-density regularity and cutoff extension.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization.HigherOrderLocalizedCutoff
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

 theorem exists_weighted_capped_interior_cutoff_H2 {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hψ : tsupport ψ.toFun ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω)=0) :
    ∃ W : WkpSpaceOn n 2 2 Ω,
      (baseRepresentative W : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => ψ.toFun x*wkpBaseCoordinateCLM U x := by
  obtain ⟨V,hV,hKV,hVΩ,hVc⟩ :=
    exists_open_between_and_isCompact_closure ψ.hasCompactSupport hΩ hψ
  have hsub : V ⊆ Ω := subset_closure.trans hVΩ
  obtain ⟨K,hK,hreg⟩ := exists_weighted_capped_interior_H2_constant hΩ hΩb hV hVc hVΩ p ε L hp hε hL
  obtain ⟨f,W,hf,hW,_,_⟩ := hreg b hb hbc U hweak
  let Y := extendByCutoff (n := n) (k := 2) (p := (2 : ENNReal)) hV hsub ψ hKV W
  have hY := extendByCutoff_base_ae (n := n) (k := 2) (p := (2 : ENNReal)) hV hsub ψ hKV W
  have hbase : wkpBaseCoordinateCLM W=restrictDerivLp hsub (wkpBaseCoordinateCLM U) := by
    have hh := congrArg (fun Z : WkpSpaceOn n 1 2 V => wkpBaseCoordinateCLM Z) hW
    simpa only [wkpBaseCoordinateCLM_lowerOrderCLM,wkpBaseCoordinateCLM_restrictCLM] using hh
  have hWAE : baseRepresentative W=ᵐ[domainMeasure n V] baseRepresentative U := by
    filter_upwards [restrictDerivLp_apply_ae hsub (wkpBaseCoordinateCLM U)] with x hx
    change wkpBaseCoordinateCLM W x=wkpBaseCoordinateCLM U x
    rw [hbase]
    exact hx
  have hWfull := (ae_restrict_iff' hV.measurableSet).mp hWAE
  refine ⟨Y,?_⟩
  filter_upwards [hY,ae_restrict_of_ae hWfull] with x hy hx
  rw [hy]
  by_cases hxV : x ∈ V
  · rw [hx hxV]
    rfl
  · have hzero : ψ.toFun x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hxV (hKV ht))
    rw [hzero,zero_mul,zero_mul]

end WeightedCalderon.CriticalRegularity
