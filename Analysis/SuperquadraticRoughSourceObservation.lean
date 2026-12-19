module

public import SuperquadraticRoughSourcePotential
public import SuperquadraticSourceVectorPairing
public import BoundarySourceObservationPairing
public import LocalIntegralTestSeparation

/-! Actual recovery of arbitrary compact L2 source states from the genuine
Green convolution in EVERY actual local H1 observation containing the
source support. True Fubini duality and the actual all-form source
identity identify every compact test pairing. The proved local L1 and
actual H1 base integrability then give genuine AE equality. No smoothness
of F, global H1 state, pole-L2 row or desired recovery certificate is an
input. Observation maps are the actual proved source framework maps,
characterized by their test restrictions. Codex AI;
all-form observation identity by Codex AI. -/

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

 theorem actualSuperquadraticKernelSourcePotential_test_observation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hKV : K ⊆ V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ η : SmoothTest D.carrier, I (e η) = testRestriction D V hV η)
    (φ : SmoothTest (⟨V,hV⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    Integrable (fun x => φ x * potential F x) (domainMeasure D.carrier) ∧
      Integrable (fun x => φ x * wkpBaseCoordinateCLM (I (T K hK hKR F)) x)
        (domainMeasure D.carrier) ∧
      (∫ x, φ x * potential F x ∂domainMeasure D.carrier) =
        ∫ x, φ x * wkpBaseCoordinateCLM (I (T K hK hKR F)) x ∂domainMeasure D.carrier := by
  let ψ : SmoothTest Ropen := openTestInclusion Ropen ⟨V,hV⟩ hVR φ
  have hψ (x : Space (m+1)) : ψ x = φ x := rfl
  have hψV : tsupport (ψ : Space (m+1) → ℝ) ⊆ V := φ.tsupport_subset
  have hS : ∀ᵐ x ∂domainMeasure D.carrier,
      x ∉ tsupport (ψ : Space (m+1) → ℝ) → rsource ψ x = 0 := by
    filter_upwards [regularTestSource_ae D.carrier Ropen D.bounded hRΩ ψ] with x hx hxS
    rw [hx,image_eq_zero_of_notMem_tsupport hxS]
  have hr : reading ψ =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I (vec ψ)) : Space (m+1) → ℝ) :=
    actualBoundarySmoothReading_ae_observation D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      (tsupport (ψ : Space (m+1) → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset ψ subset_rfl
      V hV hVR I hi
  have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) := hVR.trans hRΩ
  have hμ : (domainMeasure D.carrier).restrict V = SobolevSpace.domainMeasure (m+1) V := by
    rw [domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict hV.measurableSet,
      inter_eq_left.mpr hVΩ]
  have hr' : reading ψ =ᵐ[(domainMeasure D.carrier).restrict V]
      (wkpBaseCoordinateCLM (I (vec ψ)) : Space (m+1) → ℝ) := by
    rw [hμ]
    exact hr
  have hcond := (ae_restrict_iff' hV.measurableSet).mp hr'
  have hEqF : (fun x => F x * wkpBaseCoordinateCLM (I (vec ψ)) x)
      =ᵐ[domainMeasure D.carrier] fun x => F x * reading ψ x := by
    filter_upwards [hFK,hcond] with x hxF hx
    by_cases hxK : x ∈ K
    · rw [← hx (hKV hxK)]
    · rw [hxF hxK,zero_mul,zero_mul]
  have hf := actualBoundarySourceOperator_all_form_observation D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    K hK hKR F hFK V hV hKV hVR I hi (vec ψ)
  have hg := actualBoundarySourceOperator_all_form_observation D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    (tsupport (ψ : Space (m+1) → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset
    (rsource ψ) hS V hV hψV hVR I hi (T K hK hKR F)
  have hEqG : (fun x => rsource ψ x * wkpBaseCoordinateCLM (I (T K hK hKR F)) x)
      =ᵐ[domainMeasure D.carrier]
        fun x => φ x * wkpBaseCoordinateCLM (I (T K hK hKR F)) x := by
    filter_upwards [regularTestSource_ae D.carrier Ropen D.bounded hRΩ ψ] with x hx
    rw [hx,hψ x]
  have ht := actualSuperquadraticKernelSourcePotential_test_pairing
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    K hK hKR F hFK ψ
  refine ⟨ht.1.congr (Eventually.of_forall fun x => congrArg (fun t => t * potential F x) (hψ x)),hg.1.congr hEqG,?_⟩
  calc
    _ = ∫ x, ψ x * potential F x ∂domainMeasure D.carrier :=
      integral_congr_ae (Eventually.of_forall fun x => congrArg (fun t => t * potential F x) (hψ x).symm)
    _ = ∫ x, F x * reading ψ x ∂domainMeasure D.carrier := ht.2.2
    _ = ∫ x, F x * wkpBaseCoordinateCLM (I (vec ψ)) x ∂domainMeasure D.carrier :=
      (integral_congr_ae hEqF).symm
    _ = ⟪T K hK hKR F,vec ψ⟫_ℝ := hf.2.symm
    _ = ⟪vec ψ,T K hK hKR F⟫_ℝ := real_inner_comm _ _
    _ = ∫ x, rsource ψ x * wkpBaseCoordinateCLM (I (T K hK hKR F)) x ∂domainMeasure D.carrier := hg.2
    _ = ∫ x, φ x * wkpBaseCoordinateCLM (I (T K hK hKR F)) x ∂domainMeasure D.carrier :=
      integral_congr_ae hEqG

 theorem actualSuperquadraticKernelSourcePotential_ae_observation_containing_support
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hKV : K ⊆ V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ η : SmoothTest D.carrier, I (e η) = testRestriction D V hV η) :
    potential F =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I (T K hK hKR F)) : Space (m+1) → ℝ) := by
  have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) := hVR.trans hRΩ
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) V) :=
    ⟨by
      change (volume : Measure (Space (m+1))).restrict V univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt
        (D.bounded.subset hVΩ).isCompact_closure.measure_lt_top⟩
  let v : Space (m+1) → ℝ := (wkpBaseCoordinateCLM (I (T K hK hKR F)) : Space (m+1) → ℝ)
  have hv : IntegrableOn v V (volume : Measure (Space (m+1))) := by
    simpa only [IntegrableOn,SobolevSpace.domainMeasure] using
      (Lp.memLp (wkpBaseCoordinateCLM (I (T K hK hKR F)))).integrable (by norm_num)
  have hpot := (actualSuperquadraticKernelSourcePotential_locallyIntegrable
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    K hK hKR F hFK).mono_set hVR
  have hAE := locallyIntegrable_ae_eq_of_compact_test_pairings D.carrier V hV hVΩ
    (potential F) v hpot hv.locallyIntegrableOn (by
      intro φ
      have ht := actualSuperquadraticKernelSourcePotential_test_observation
        D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        K hK hKR F hFK V hV hKV hVR I hi φ
      calc
        (∫ x, potential F x * φ x ∂domainMeasure D.carrier) =
            ∫ x, φ x * potential F x ∂domainMeasure D.carrier :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
        _ = ∫ x, φ x * v x ∂domainMeasure D.carrier := ht.2.2
        _ = ∫ x, v x * φ x ∂domainMeasure D.carrier :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _))
  simpa only [SobolevSpace.domainMeasure] using hAE

end WeightedCalderon.SuperquadraticSource
end
