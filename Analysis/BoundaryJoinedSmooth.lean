module

public import BoundaryJoinedCanonical
public import RegularReadingFrames
public import SmoothSourceCoherence
public import LinearizedSmoothRegularity
public import LocalTensorEquation
public import CompatibleSmoothGluing
public import PDE.Analysis.MeasureTheory.LocalRepresentative

/-! True smooth source readings on the FULL boundary-joined regular union.
Actual arbitrarily small regular H1 frames are constructed, genuine tensor
regularity gives smooth local readings, and dense-core restriction equality
proves pointwise compatibility. Pointwise smooth gluing is followed by a
COUNTABLE subcover for every AE claim. No global H1 state, common exterior
anchor, common lower gradient band, smooth-reading witness or gluing
certificate is supplied to the actual selected source theorem.
Author: Codex AI. Reuses the actual frame, dense-core,
source and smooth-regularity proofs of Codex AI and the
attributed PDEAtlas/Mathlib restriction, gluing and elliptic foundations. -/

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

 theorem observation_base_agree_on_overlap
    (V W : Set (Space (m+1))) (hV : IsOpen V) (hW : IsOpen W)
    (I : (M).toSubmodule →L[ℝ] H¹(V)) (J : (M).toSubmodule →L[ℝ] H¹(W))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (hj : ∀ φ : SmoothTest D.carrier, J (e φ) = testRestriction D W hW φ)
    (z : (M).toSubmodule) :
    (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (V ∩ W)]
        (wkpBaseCoordinateCLM (J z) : Space (m+1) → ℝ) := by
  have hmaps := representatives_agree_on_overlap D C hp hC γ a hγm hγnonneg hγC ha
    V W hV hW I J hi hj
  have heq : restrictCLM (hV.inter hW).measurableSet (inter_subset_left : V ∩ W ⊆ V) (I z) =
      restrictCLM (hV.inter hW).measurableSet (inter_subset_right : V ∩ W ⊆ W) (J z) :=
    congrArg (fun L : (M).toSubmodule →L[ℝ] H¹(V ∩ W) ↦ L z) hmaps
  have hiAE := restrictCLM_apply_ae (hV.inter hW).measurableSet
    (inter_subset_left : V ∩ W ⊆ V) (I z) (baseIndex (m+1) 1)
  have hjAE := restrictCLM_apply_ae (hV.inter hW).measurableSet
    (inter_subset_right : V ∩ W ⊆ W) (J z) (baseIndex (m+1) 1)
  rw [heq] at hiAE
  exact hiAE.symm.trans hjAE

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne in
 theorem exists_smooth_source_reading_on_boundaryJoined
    (hγR : ContDiffOn ℝ ∞ γ Rstar) (haR : ContDiffOn ℝ ∞ a Rstar)
    (F : Source) (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f)
    (z : (M).toSubmodule)
    (hz : ∀ φ : SmoothTest D.carrier, ⟪z,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier) :
    ∃ v : Space (m+1) → ℝ, ContDiffOn ℝ ∞ v Rstar ∧
      ∀ V : Set (Space (m+1)), ∀ hV : IsOpen V, V ⊆ Rstar →
        ∀ I : (M).toSubmodule →L[ℝ] H¹(V),
          (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) →
          v =ᵐ[SobolevSpace.domainMeasure (m+1) V]
            (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ) := by
  classical
  have hR : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  have hRΩ : Rstar ⊆ (D.carrier : Set (Space (m+1))) :=
    (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
  have hlocal (q : Rstar) :
      ∃ V : Set (Space (m+1)), ∃ hV : IsOpen V, (q : Space (m+1)) ∈ V ∧ V ⊆ Rstar ∧
        ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
          (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) ∧
          ∃ g : Space (m+1) → ℝ, ContDiffOn ℝ ∞ g V ∧
            g =ᵐ[SobolevSpace.domainMeasure (m+1) V]
              (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ) := by
    obtain ⟨δ,V,hV,hδ,hqV,_hVc,hVR,hband,I,hi⟩ :=
      exists_local_reading_frame_in D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
        hγlo hγhi hahi haCont Γ hΓ hΓne Rstar hR q q.2 q.2
    have hVR' : V ⊆ Rstar := fun x hx ↦ (hVR (subset_closure hx)).1
    have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) := hVR'.trans hRΩ
    let FV := restrictDerivLp hVΩ F
    have hFV : (FV : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) V] f :=
      (restrictDerivLp_apply_ae hVΩ F).trans (ae_mono (domainMeasure_le hVR') hF)
    have htested := LinearizedLocal.tested_tensor_on_window D.carrier V hV hVΩ p γ a F (I z)
      (fun φ hs ↦ (source_equation_regular_test D C hp hC γ a hγm hγnonneg hγC ha
        V hV I hi F z hz φ hs).2.2)
    obtain ⟨g,hg,hgrep⟩ := LinearizedLocal.exists_smooth_representative_of_tested_tensor V hV
      p c C δ N (by linarith) hc hC hδ hN γ a (hγR.mono hVR') (haR.mono hVR')
      (fun x hx ↦ hγlo x (hVΩ hx)) (fun x hx ↦ hγhi x (hVΩ hx)) hband
      (fun x hx ↦ hahi x (hVΩ hx)) FV f (hf.mono hVR') hFV (I z) htested
    exact ⟨V,hV,hqV,hVR',I,hi,g,hg,hgrep⟩
  choose V hV hqV hVR I hi g hg hgrep using hlocal
  have hcompat (q r : Rstar) : EqOn (g q) (g r) (V q ∩ V r) :=
    GreenSource.smooth_extensions_agree_on_overlap D e
      (testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha)
      (V q) (V r) (hV q) (hV r) (fun z ↦ I q z) (fun z ↦ I r z) (I q).continuous (I r).continuous
      (hi q) (hi r) z (g q) (g r) (hg q).continuousOn (hg r).continuousOn (hgrep q) (hgrep r)
  have hcover : Rstar ⊆ ⋃ q : Rstar, V q := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hqV ⟨x,hx⟩⟩
  obtain ⟨v,hv,hvg⟩ := GreenSource.exists_smooth_gluing_of_compatible_local_family
    Rstar V hV hVR hcover g hg hcompat
  refine ⟨v,hv,?_⟩
  intro W hW hWR J hj
  have hcov : W ⊆ ⋃ q : Rstar, W ∩ V q := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hWR hx⟩,hx,hqV ⟨x,hWR hx⟩⟩
  obtain ⟨s,hs,hscov⟩ :=
    (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover
      (fun q : Rstar ↦ W ∩ V q) (fun q ↦ hW.inter (hV q)) hcov
  apply ae_restrict_of_ae_restrict_of_subset hscov
  apply (ae_eq_restrict_biUnion_iff (fun q : Rstar ↦ W ∩ V q) hs v
    (wkpBaseCoordinateCLM (J z) : Space (m+1) → ℝ)).mpr
  intro q _
  have hvgAE : v =ᵐ[volume.restrict (W ∩ V q)] g q :=
    ae_restrict_of_forall_mem (hW.inter (hV q)).measurableSet
      (fun x hx ↦ hvg q hx.2)
  have hgrep' : g q =ᵐ[SobolevSpace.domainMeasure (m+1) (W ∩ V q)]
      (wkpBaseCoordinateCLM (I q z) : Space (m+1) → ℝ) :=
    ae_mono (domainMeasure_le inter_subset_right) (hgrep q)
  have hJI := observation_base_agree_on_overlap D C hp hC γ a hγm hγnonneg hγC ha
    W (V q) hW (hV q) J (I q) hj (hi q) z
  exact hvgAE.trans (hgrep'.trans hJI.symm)

 theorem actualBoundarySource_exists_smooth_reading
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (hγR : ContDiffOn ℝ ∞ γ Rstar) (haR : ContDiffOn ℝ ∞ a Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f) :
    ∃ v : Space (m+1) → ℝ, ContDiffOn ℝ ∞ v Rstar ∧
      ∀ V : Set (Space (m+1)), ∀ hV : IsOpen V, V ⊆ Rstar →
        ∀ I : (M).toSubmodule →L[ℝ] H¹(V),
          (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) →
          v =ᵐ[SobolevSpace.domainMeasure (m+1) V]
            (wkpBaseCoordinateCLM (I (actualBoundarySourceOperator D c C N hp hc hC hN γ a
              hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F)) :
                Space (m+1) → ℝ) := by
  apply exists_smooth_source_reading_on_boundaryJoined D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR F f hf hF
  exact actualBoundarySourceOperator_tested D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hFK

end WeightedCalderon.SuperquadraticSource
