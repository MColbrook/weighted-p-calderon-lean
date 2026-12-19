module

public import NoncriticalWindows
public import LocalGradientRestriction
public import LinearizedSmoothRegularity
public import PDE.Analysis.MeasureTheory.LocalRepresentative

/-! Smooth representatives on a whole actual open regular set without
assuming one uniform lower gradient band on that set. Actual small
noncritical windows provide local bands, the genuine restricted tensor
source equation gives local smooth representatives, and PDEAtlas's
proved open-overlap/countable gluing theorem supplies one smooth
representative. The only analytic equation premise is the displayed
original compact-test source equation; actual source constructions
discharge it. No smooth-solution or Green certificate is an input.
Reuse: PDEAtlas LocalRepresentative, Apache-2.0, immutable pin
5667695a5658fd715b2b0066e961f33fe056b258, and the attributed existing
DJ tensor/regularity/restriction proofs. New bridge: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem physical_source_smooth_on_regular {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (R : Set (Space n)) (hR : IsOpen R)
    (hRΩ : R ⊆ (Ω : Set (Space n)))
    (p c C N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hlo : ∀ x ∈ R, c ≤ γ x) (hhi : ∀ x ∈ R, γ x ≤ C)
    (hne : ∀ x ∈ R, a x ≠ 0) (hahi : ∀ x ∈ R, ‖a x‖ ≤ N)
    (F : DerivLp n 2 (Ω : Set (Space n))) (f : Space n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f R)
    (hF : (F : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n R] f)
    (u : H¹((Ω : Set (Space n))))
    (hsource : ∀ ψ : SmoothTest Ω, tsupport (ψ : Space n → ℝ) ⊆ R →
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),gradient (ψ : Space n → ℝ) x⟫_ℝ
        ∂domainMeasure Ω) = ∫ x, F x * ψ x ∂domainMeasure Ω) :
    ∃ v : Space n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v R ∧
      v =ᵐ[SobolevSpace.domainMeasure n R] (wkpBaseCoordinateCLM u : Space n → ℝ) := by
  obtain ⟨v,hv,hvrep⟩ : ∃ v : Space n → ℝ, (∀ x ∈ R, ContDiffAt ℝ (⊤ : ℕ∞) v x) ∧
      v =ᵐ[SobolevSpace.domainMeasure n R] (wkpBaseCoordinateCLM u : Space n → ℝ) := by
    apply MeasureTheory.exists_contDiffAt_ae_eq_of_locally (μ := (volume : Measure (Space n)))
    intro q hq
    obtain ⟨δ,V,hV,hδ,hqV,hVc,hVcR,hband⟩ :=
      exists_noncritical_window_in R hR a ha.continuousOn hne R hR q hq hq
    have hVR : V ⊆ R := fun x hx => (hVcR (subset_closure hx)).1
    have hVΩ : V ⊆ (Ω : Set (Space n)) := hVR.trans hRΩ
    let uV := restrictCLM hV.measurableSet hVΩ u
    let FV := restrictDerivLp hVΩ F
    have hFV : (FV : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n V] f :=
      (restrictDerivLp_apply_ae hVΩ F).trans (ae_mono (domainMeasure_le hVR) hF)
    have htested := LinearizedLocal.tested_tensor_of_global_state (n := n) Ω V hV hVΩ p γ a F u
      (fun ψ hs => hsource ψ (hs.trans hVR))
    obtain ⟨w,hw,hwrep⟩ := LinearizedLocal.exists_smooth_representative_of_tested_tensor (n := n)
      V hV p c C δ N hp hc hC hδ hN γ a (hγ.mono hVR) (ha.mono hVR)
      (fun x hx => hlo x (hVR hx)) (fun x hx => hhi x (hVR hx)) hband (fun x hx => hahi x (hVR hx))
      FV f (hf.mono hVR) hFV uV htested
    refine ⟨V,hV,hqV,hVR,w,hw,?_⟩
    filter_upwards [hwrep,restrictDerivLp_apply_ae hVΩ (wkpBaseCoordinateCLM u)] with x hx hbase
    change w x = restrictDerivLp hVΩ (wkpBaseCoordinateCLM u) x at hx
    exact hx.trans hbase
  exact ⟨v,fun x hx => (hv x hx).contDiffWithinAt,hvrep⟩

end WeightedCalderon.GreenSource
end
