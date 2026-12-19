module

public import ContinuousSuperquadraticGreenKernel
public import SuperquadraticRoughSourceRecovery

/-! Raw original-weight kernel recovery of arbitrary compact L2 sources.
The literal actual kernel convolution agrees AE with EVERY genuine local
H1 observation of the SAME actual continuousBoundarySourceOperator.
It is locally integrable and has the true weak original DJ source equation.
Actual row integrability is asserted AE, not at every pole for rough data.
All numerical/Lp data are constructed by the SAME actualContinuousSourceBounds
selector as the raw kernel and inverse. No global H1 representative or
source/Green certificate. Fixed background closure continuity and actual
regular-union smoothness stay explicit. Author: Codex AI;
reuses canonical source/readout foundations by Codex AI. -/

@[expose] public section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.Accessibility
open scoped ENNReal ContDiff Distributions

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))

local notation "bounds" => actualContinuousSourceBounds D p γ a hγ haCont
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "γsmooth" => original_weight_smooth_on_boundaryJoined D γ a hγ Γ


open EllipticPdes
open scoped InnerProductSpace Sobolev Topology

local notation "Ropen" => (⟨Rstar,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  (bounds).upper hp (bounds).upper_nonneg γ a (bounds).weight_measurable
  (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
local notation "e" => testEmbedding D (bounds).upper hp (bounds).upper_nonneg γ a
  (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
local notation "rsource" => regularTestSource D.carrier Ropen D.bounded hRΩ
local notation "Kern" => continuousSuperquadraticGreenKernel D hp γ a hγ haCont Γ hΓ hΓne haR


local notation "numericPotential" =>
  actualSuperquadraticKernelSourcePotential
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

 def continuousSuperquadraticKernelSourcePotential
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) : Space (m+1) → ℝ :=
  fun x => ∫ y, Kern (x,y) * F y ∂domainMeasure D.carrier

local notation "potential" => continuousSuperquadraticKernelSourcePotential D hp γ a hγ haCont Γ hΓ hΓne haR

 theorem continuousSuperquadraticKernelSourcePotential_locallyIntegrable
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0) :
    LocallyIntegrableOn (potential F) Rstar :=
  actualSuperquadraticKernelSourcePotential_locallyIntegrable
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR K hK hKR F hFK

 theorem continuousSuperquadraticKernelSourcePotential_rows_integrable_on_compact_ae
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (L : Set (Space (m+1))) (hL : IsCompact L) (hLR : L ⊆ Rstar) :
    ∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict L,
      Integrable (fun y => Kern (x,y) * F y) (domainMeasure D.carrier) :=
  actualSuperquadraticGreenKernel_source_rows_integrable_on_compact_ae
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR K hK hKR F hFK L hL hLR

 theorem continuousSuperquadraticKernelSourcePotential_ae_observation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ η : SmoothTest D.carrier, I (e η) = testRestriction D V hV η) :
    potential F =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I (continuousBoundarySourceOperator
        D hp γ a hγ haCont Γ hΓ hΓne K hK hKR F)) : Space (m+1) → ℝ) :=
  actualSuperquadraticKernelSourcePotential_ae_observation
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR K hK hKR F hFK V hV hVR I hi

 theorem continuousSuperquadraticKernelSourcePotential_local_H1_and_equation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (L : Set (Space (m+1))) (hL : IsCompact L) (hLR : L ⊆ Rstar) :
    ∃ V : Set (Space (m+1)), ∃ hV : IsOpen V, L ⊆ V ∧ closure V ⊆ Rstar ∧
      ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ η : SmoothTest D.carrier, I (e η) = testRestriction D V hV η) ∧
        potential F =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (I (continuousBoundarySourceOperator
            D hp γ a hγ haCont Γ hΓ hΓne K hK hKR F)) : Space (m+1) → ℝ) ∧
        ∀ φ : SmoothTest D.carrier, tsupport (φ : Space (m+1) → ℝ) ⊆ V →
          Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
            (wkpGradientCLM (I (continuousBoundarySourceOperator
              D hp γ a hγ haCont Γ hΓ hΓne K hK hKR F)) x),gradient (φ : Space (m+1) → ℝ) x⟫_ℝ)
            (domainMeasure D.carrier) ∧
          Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
          (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I (continuousBoundarySourceOperator
                D hp γ a hγ haCont Γ hΓ hΓne K hK hKR F)) x),
              gradient (φ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier) =
            ∫ x, F x * φ x ∂domainMeasure D.carrier :=
  actualSuperquadraticKernelSourcePotential_local_H1_and_equation
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR K hK hKR F hFK L hL hLR

end WeightedCalderon.SuperquadraticSource
end
