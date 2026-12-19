module

public import SuperquadraticRoughSourceRecovery
public import BoundaryJoinedObservationLocalization
public import SuperquadraticSourceVectorPairing
public import BoundarySourceObservationPairing
public import LocalIntegralTestSeparation

/-! Actual weighted source pairing of arbitrary compact L2 sources with
the true superquadratic Green convolution. The all-form source identity and
proved EVERY-observation recovery give real integrability, the exact Hilbert
pairing and reciprocity. Sources may overlap and need not be smooth. No
pointwise rough-source readout, pole L2 bound or global H1 state is assumed.
Author: Codex AI; reuses actual source/load interfaces
by Codex AI and attributed pinned integration foundations. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology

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
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha Rstar

local notation "globalGreen" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "Ropen" => (⟨Rstar,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
local notation "reading" => actualCompactBoundaryReading D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "smooth" => actualCompactBoundaryReading_smooth D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "reciprocity" => actualCompactBoundaryReading_integral_reciprocity D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
local notation "rsource" => regularTestSource D.carrier Ropen D.bounded hRΩ
local notation "vec" => actualCompactBoundarySourceVector D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
local notation "potential" => actualSuperquadraticKernelSourcePotential
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualSuperquadraticKernelSourcePotential_pairing
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKR : K ⊆ Rstar) (hLR : L ⊆ Rstar)
    (F G : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (hGL : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ L → G y = 0) :
    Integrable (fun x => F x * potential G x) (domainMeasure D.carrier) ∧
    Integrable (fun x => potential F x * G x) (domainMeasure D.carrier) ∧
    ⟪T K hK hKR F,T L hL hLR G⟫_ℝ =
      (∫ x, F x * potential G x ∂domainMeasure D.carrier) ∧
    (∫ x, F x * potential G x ∂domainMeasure D.carrier) =
      ∫ x, potential F x * G x ∂domainMeasure D.carrier := by
  obtain ⟨V,hV,hKLV,_hVc,hVR,I,hi,_hb⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
      (K ∪ L) (hK.union hL) (union_subset hKR hLR)
  have hVR' : V ⊆ Rstar := fun x hx ↦ hVR (subset_closure hx)
  have hKV : K ⊆ V := fun x hx ↦ hKLV (Or.inl hx)
  have hLV : L ⊆ V := fun x hx ↦ hKLV (Or.inr hx)
  have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) := hVR'.trans hRΩ
  have hμ : (domainMeasure D.carrier).restrict V =
      SobolevSpace.domainMeasure (m+1) V := by
    simp only [domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict hV.measurableSet,
      inter_eq_left.mpr hVΩ]
  have hreadF := actualSuperquadraticKernelSourcePotential_ae_observation
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    K hK hKR F hFK V hV hVR' I hi
  have hreadG := actualSuperquadraticKernelSourcePotential_ae_observation
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    L hL hLR G hGL V hV hVR' I hi
  have hcondF : ∀ᵐ x ∂domainMeasure D.carrier,
      x ∈ V → potential F x = wkpBaseCoordinateCLM (I (T K hK hKR F)) x :=
    (ae_restrict_iff' hV.measurableSet).mp (by rwa [hμ])
  have hcondG : ∀ᵐ x ∂domainMeasure D.carrier,
      x ∈ V → potential G x = wkpBaseCoordinateCLM (I (T L hL hLR G)) x :=
    (ae_restrict_iff' hV.measurableSet).mp (by rwa [hμ])
  have hEqF : (fun x => F x * wkpBaseCoordinateCLM (I (T L hL hLR G)) x)
      =ᵐ[domainMeasure D.carrier] fun x => F x * potential G x := by
    filter_upwards [hFK,hcondG] with x hx hread
    by_cases hxK : x ∈ K
    · rw [hread (hKV hxK)]
    · rw [hx hxK,zero_mul,zero_mul]
  have hEqG : (fun x => G x * wkpBaseCoordinateCLM (I (T K hK hKR F)) x)
      =ᵐ[domainMeasure D.carrier] fun x => potential F x * G x := by
    filter_upwards [hGL,hcondF] with x hx hread
    by_cases hxL : x ∈ L
    · rw [hread (hLV hxL),mul_comm]
    · rw [hx hxL,zero_mul,mul_zero]
  have hf := actualBoundarySourceOperator_all_form_observation D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    K hK hKR F hFK V hV hKV hVR' I hi (T L hL hLR G)
  have hg := actualBoundarySourceOperator_all_form_observation D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    L hL hLR G hGL V hV hLV hVR' I hi (T K hK hKR F)
  have hpF := hf.2.trans (integral_congr_ae hEqF)
  have hpG := hg.2.trans (integral_congr_ae hEqG)
  exact ⟨hf.1.congr hEqF,hg.1.congr hEqG,hpF,
    hpF.symm.trans ((real_inner_comm _ _).trans hpG)⟩

end WeightedCalderon.SuperquadraticSource
end
