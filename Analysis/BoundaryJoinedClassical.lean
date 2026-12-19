module

public import BoundaryJoinedSmooth
public import ClassicalTensorSource

/-! The smooth full-union reading of the actual weighted source has the
literal inhomogeneous negative DJ divergence at every regular point.
A genuine local H1 frame is constructed at that point. The actual compact
source identity is restricted to that frame, the forcing representative is
identified AE, and the proved classical tensor source theorem applies.
No global H1 state, global lower gradient band, classical PDE certificate
or source/point law is assumed. Author: Codex AI;
reuses the actual frame/source/classical proofs of Codex AI
Codex AI and their attributed PDEAtlas/Mathlib foundations. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff
open SobolevSpace.GraphSpace

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne in
 theorem boundaryJoined_reading_classical_source
    (hγR : ContDiffOn ℝ ∞ γ Rstar) (haR : ContDiffOn ℝ ∞ a Rstar)
    (F : Source) (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f)
    (z : (M).toSubmodule)
    (hz : ∀ φ : SmoothTest D.carrier, ⟪z,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier)
    (v : Space (m+1) → ℝ) (hv : ContDiffOn ℝ ∞ v Rstar)
    (hrep : ∀ V : Set (Space (m+1)), ∀ hV : IsOpen V, V ⊆ Rstar →
      ∀ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) →
        v =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ)) :
    ∀ q ∈ Rstar, -(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun y ↦ fluxDerivative p (γ y) (a y) (gradient v y) i) q) = f q := by
  intro q hq
  obtain ⟨V,hV,hqV,_hVc,hVR,I,hi,_⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne {q} isCompact_singleton (singleton_subset_iff.mpr hq)
  have hVR' : V ⊆ Rstar := fun x hx ↦ hVR (subset_closure hx)
  have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) := hVR'.trans
    ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
  have hFv : (restrictDerivLp hVΩ F : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) V] f :=
    (restrictDerivLp_apply_ae hVΩ F).trans (ae_mono (domainMeasure_le hVR') hF)
  have htested := LinearizedLocal.tested_tensor_on_window D.carrier V hV hVΩ p γ a F (I z)
    (fun φ hs ↦ (source_equation_regular_test D C hp hC γ a hγm hγnonneg hγC ha
      V hV I hi F z hz φ hs).2.2)
  have htested' (φ : TestFunctionOn (m+1) V) :
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I z) x),gradient φ.1.toFun x⟫_ℝ
        ∂SobolevSpace.domainMeasure (m+1) V) =
        ∫ x, f x * φ.1.toFun x ∂SobolevSpace.domainMeasure (m+1) V :=
    (htested φ).trans (integral_congr_ae (hFv.mono (fun x hx ↦ congrArg (· * φ.1.toFun x) hx)))
  exact LinearizedLocal.classical_linearized_negative_divergence_eq_source_of_tested_tensor V hV p
    γ a (hγR.mono hVR') (haR.mono hVR')
    (fun x hx ↦ (boundaryJoinedRegular_subset_regular D.carrier a Γ (hVR' hx)).2)
    (I z) v f (hv.mono hVR') (hrep V hV hVR' I hi) (hf.continuousOn.mono hVR')
    htested' q (hqV (mem_singleton q))

end WeightedCalderon.SuperquadraticSource
