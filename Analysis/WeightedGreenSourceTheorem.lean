module

public import ContinuousBoundarySourceSpecification
public import ContinuousSuperquadraticRoughPairing
public import ContinuousSuperquadraticGreenEquations
public import ContinuousSuperquadraticGreenComparison
public import SingularRoughSourcePairing
public import SingularRoughSourceRows
public import SingularGreenWindowComparison
public import SingularGreenDiagonalAction

/-! Source Theorem 4.1: complete weighted Green source clauses, assembled from
actual constructions. The two explicit branches retain the genuine original
weighted form, arbitrary compact L2 sources, canonical actual H1 readouts,
source uniqueness, both native product/diagonal laws and jointly smooth
comparison on EVERY prescribed regular window, INCLUDING diagonal extension.
Dimension two is retained. The background field is explicitly continuous on
the actual closed domain and smooth on the displayed regular region; proving
these for an arbitrary nonlinear weak solution remains a separate obligation.
No desired source, Green, inverse, gluing or regularity certificate is input.

The clause types below are copied exactly from the actual checked endpoints,
with their complete explicit quantifiers. The source-bound generation map
records each endpoint file/hash and literal copied type for review.
Author: Codex AI. Reuses the individually attributed actual
inverse/source/kernel/diagonal constructions and the separately reviewed
native product/distribution proofs by Codex AI and canonical source/readout
proofs by Codex AI. Pinned Mathlib/PDEAtlas/OpenAICalderon
attributions and licenses are retained in those sources. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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


local notation "T" => continuousBoundarySourceOperator D hp γ a hγ haCont Γ hΓ hΓne
local notation "potential" => continuousSuperquadraticKernelSourcePotential D hp γ a hγ haCont Γ hΓ hΓne haR
local notation "Kdist" => continuousSuperquadraticGreenDistribution D hp γ a hγ haCont Γ hΓ hΓne haR
local notation "noncritical" => (fun x hx => (boundaryJoinedRegular_subset_regular D.carrier a Γ hx).2)
local notation "Lx" => firstProductTestForcing Rstar hR p γ a γsmooth haR noncritical
local notation "Ly" => secondProductTestForcing Rstar hR p γ a γsmooth haR noncritical

 def superquadraticWeightedGreenConclusions : Prop :=
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (φ : SmoothTest D.carrier),
⟪T K hK hKR F,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier) ∧
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (z : (M).toSubmodule)
    (hz : ∀ φ : SmoothTest D.carrier, ⟪z,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier),
z = T K hK hKR F) ∧
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hKV : K ⊆ V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : (M).toSubmodule),
Integrable (fun x => F x * wkpBaseCoordinateCLM (I z) x) (domainMeasure D.carrier) ∧
    ⟪T K hK hKR F,z⟫_ℝ =
      ∫ x, F x * wkpBaseCoordinateCLM (I z) x ∂domainMeasure D.carrier) ∧
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ η : SmoothTest D.carrier, I (e η) = testRestriction D V hV η),
potential F =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I (continuousBoundarySourceOperator
        D hp γ a hγ haCont Γ hΓ hΓne K hK hKR F)) : Space (m+1) → ℝ)) ∧
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (L : Set (Space (m+1))) (hL : IsCompact L) (hLR : L ⊆ Rstar),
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
            ∫ x, F x * φ x ∂domainMeasure D.carrier) ∧
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0),
∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict Rstar,
      Integrable (fun y => Kern (x,y) * F y) (domainMeasure D.carrier)) ∧
  (∀ (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKR : K ⊆ Rstar) (hLR : L ⊆ Rstar)
    (F G : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (hGL : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ L → G y = 0),
Integrable (fun x => F x * potential G x) (domainMeasure D.carrier) ∧
    Integrable (fun x => potential F x * G x) (domainMeasure D.carrier) ∧
    ⟪T K hK hKR F,T L hL hLR G⟫_ℝ =
      (∫ x, F x * potential G x ∂domainMeasure D.carrier) ∧
    (∫ x, F x * potential G x ∂domainMeasure D.carrier) =
      ∫ x, potential F x * G x ∂domainMeasure D.carrier) ∧
  (ContDiffOn ℝ (⊤ : ℕ∞) Kern (regularOffDiagonal Rstar)) ∧
  (∀ (x y : Space (m+1)),
Kern (x,y) = Kern (y,x)) ∧
  (LocallyIntegrableOn Kern (Rstar ×ˢ Rstar)) ∧
  (∀ (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)),
Integrable (fun z => Kern z * φ z) ∧
      continuousSuperquadraticGreenDistribution D hp γ a hγ haCont Γ hΓ hΓne haR φ =
        ∫ z, Kern z * φ z) ∧
  (∀ (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)),
Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * firstProductForcing p γ a φ z) ∧
      (∫ z, Kern z * firstProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x)) ∧
  (∀ (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)),
Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * secondProductForcing p γ a φ z) ∧
      (∫ z, Kern z * secondProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x)) ∧
  (∀ (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)),
Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Kdist (Lx φ) = (∫ x : Space (m+1), φ (x,x)) ∧
      Kdist (Ly φ) = ∫ x : Space (m+1), φ (x,x)) ∧
  (continuousSuperquadraticGreenFirstOperatorDistribution
      D hp γ a hγ haCont Γ hΓ hΓne haR = diagonalDistribution Rstar hR ∧
    continuousSuperquadraticGreenSecondOperatorDistribution
      D hp γ a hγ haCont Γ hΓ hΓne haR = diagonalDistribution Rstar hR) ∧
  (∀ (W : TopologicalSpace.Opens (Space (m+1)))
    (hWclos : closure (W : Set (Space (m+1))) ⊆ boundaryJoinedRegular D.carrier a Γ),
∃ (δW : ℝ) (hδW : 0 < δW) (haloW : ∀ x ∈ W, δW ≤ ‖a x‖),
      ∃ H : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) H ((W : Set (Space (m+1))) ×ˢ W) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
          Kern (x,y) -
            continuousLocalDirichletGreenKernel D hp γ a hγ haCont Γ haR W hWclos
              δW hδW haloW (x,y) = H (x,y))

 theorem continuous_weighted_Green_source_theorem :
    superquadraticWeightedGreenConclusions D hp γ a hγ haCont Γ hΓ hΓne haR := by
  unfold superquadraticWeightedGreenConclusions
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact continuousBoundarySourceOperator_tested D hp γ a hγ haCont Γ hΓ hΓne
  · exact continuousBoundarySourceOperator_unique D hp γ a hγ haCont Γ hΓ hΓne
  · exact continuousBoundarySourceOperator_all_form_observation D hp γ a hγ haCont Γ hΓ hΓne
  · exact continuousSuperquadraticKernelSourcePotential_ae_observation D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticKernelSourcePotential_local_H1_and_equation D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenKernel_source_rows_integrable_ae D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticKernelSourcePotential_pairing D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenKernel_smooth D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenKernel_symmetric D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenKernel_locallyIntegrable_joint D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenDistribution_apply D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenKernel_first_product_equation D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenKernel_second_product_equation D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenDistribution_both_product_equations D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenDistribution_both_native_operator_equations D hp γ a hγ haCont Γ hΓ hΓne haR
  · exact continuousSuperquadraticGreenKernel_comparison_on_every_regular_window D hp γ a hγ haCont Γ hΓ hΓne haR

end WeightedCalderon.SuperquadraticSource

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "point" => actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "column" => actualSingularGreenColumnIntegral D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "γregular" => smoothPositiveWeight_contDiffOn_regular D γ hγ R (hRreg.trans inter_subset_left)
local notation "noncritical" => (fun x hx => (hRreg hx).2)
local notation "forcing" => uniformTestForcing R hR p γ a γregular haR noncritical


local notation "globalGreen" => Kern
local notation "Ropen" => (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "smooth" => actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR


local notation "potential" => actualSingularKernelSourcePotential D hp hp2 γ a hγ haCont R hR hRreg haR

local notation "S0" => actualSingularSourceH1 D hp hp2 γ a hγ haCont
local notation "rsource" => regularTestSource D.carrier Ropen D.bounded (hRreg.trans inter_subset_left)
local notation "hRΩ" => hRreg.trans inter_subset_left

open WeightedCalderon.SuperquadraticSource
open scoped ContDiff Distributions
local notation "Diag" => diagonalDistribution R hR
local notation "S" => actualSingularSource D hp hp2 γ a hγ haCont
local notation "Kdist" => actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "Lx" => firstProductTestForcing R hR p γ a γregular haR noncritical
local notation "Ly" => secondProductTestForcing R hR p γ a γregular haR noncritical

 def singularWeightedGreenConclusions : Prop :=
  (∀ (F : Lp ℝ 2 (domainMeasure D.carrier)),
IsH10SourceSolution D p γ a F (S F)) ∧
  (∀ F : Lp ℝ 2 (domainMeasure D.carrier),
  ∀ U : H¹₀((D.carrier : Set (Space (m+1)))),
    IsH10SourceSolution D p γ a F U → U = S F) ∧
  (∀ (F G : Lp ℝ 2 (domainMeasure D.carrier)),
⟪wkpBaseCoordinateCLM (S F).val,G⟫_ℝ = ⟪F,wkpBaseCoordinateCLM (S G).val⟫_ℝ) ∧
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0),
potential F =ᵐ[SobolevSpace.domainMeasure (m+1) R]
      (wkpBaseCoordinateCLM (S0 F) : Space (m+1) → ℝ)) ∧
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0),
potential F =ᵐ[SobolevSpace.domainMeasure (m+1) R]
      (wkpBaseCoordinateCLM (S0 F) : Space (m+1) → ℝ) ∧
    ∀ φ : SmoothTest D.carrier, tsupport (φ : Space (m+1) → ℝ) ⊆ R →
      Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
        (wkpGradientCLM (S0 F) x),gradient (φ : Space (m+1) → ℝ) x⟫_ℝ)
        (domainMeasure D.carrier) ∧
      Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S0 F) x),
          gradient (φ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier) =
        ∫ x, F x * φ x ∂domainMeasure D.carrier) ∧
  (∀ (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0),
∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict R,
      Integrable (fun y => globalGreen (x,y) * F y) (domainMeasure D.carrier)) ∧
  (∀ (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKR : K ⊆ R) (hLR : L ⊆ R)
    (F G : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (hGL : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ L → G y = 0),
Integrable (fun x => F x * potential G x) (domainMeasure D.carrier) ∧
    Integrable (fun x => potential F x * G x) (domainMeasure D.carrier) ∧
    Integrable (fun x => ⟪wkpGradientCLM (S0 F) x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (S0 G) x)⟫_ℝ) (domainMeasure D.carrier) ∧
    (∫ x, ⟪wkpGradientCLM (S0 F) x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (S0 G) x)⟫_ℝ ∂domainMeasure D.carrier) =
      (∫ x, F x * potential G x ∂domainMeasure D.carrier) ∧
    (∫ x, F x * potential G x ∂domainMeasure D.carrier) =
      ∫ x, potential F x * G x ∂domainMeasure D.carrier) ∧
  (ContDiffOn ℝ (⊤ : ℕ∞) Kern (regularOffDiagonal R)) ∧
  (∀ (x y : Space (m+1)),
Kern (x,y) = Kern (y,x)) ∧
  (LocallyIntegrableOn Kern (R ×ˢ R)) ∧
  (∀ (φ : 𝓓(kernelProductDomain R hR, ℝ)),
Integrable (fun z => Kern z * φ z) volume ∧
      actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR φ =
        ∫ z, Kern z * φ z) ∧
  (∀ (φ : 𝓓(kernelProductDomain R hR,ℝ)),
Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * firstProductForcing p γ a φ z) ∧
      (∫ z, Kern z * firstProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x)) ∧
  (∀ (φ : 𝓓(kernelProductDomain R hR,ℝ)),
Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * secondProductForcing p γ a φ z) ∧
      (∫ z, Kern z * secondProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x)) ∧
  (∀ (φ : 𝓓(kernelProductDomain R hR,ℝ)),
Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR
        (firstProductTestForcing R hR p γ a γregular haR noncritical φ) =
          (∫ x : Space (m+1), φ (x,x)) ∧
      actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR
        (secondProductTestForcing R hR p γ a γregular haR noncritical φ) =
          ∫ x : Space (m+1), φ (x,x)) ∧
  (actualSingularGreenFirstOperatorDistribution D hp hp2 γ a hγ haCont R hR hRreg haR =
      Diag ∧
    actualSingularGreenSecondOperatorDistribution D hp hp2 γ a hγ haCont R hR hRreg haR =
      Diag) ∧
  (∀ (W : TopologicalSpace.Opens (Space (m+1))) (hWclos : closure (W : Set (Space (m+1))) ⊆ R),
∃ (c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
        (hlo : ∀ x ∈ W, c ≤ γ x) (hhi : ∀ x ∈ W, γ x ≤ C)
        (halo : ∀ x ∈ W, δ ≤ ‖a x‖) (hahi : ∀ x ∈ W, ‖a x‖ ≤ N),
      ∃ H : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) H ((W : Set (Space (m+1))) ×ˢ W) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ≠ y → globalGreen (x,y) -
          uniformGreenKernel (m := m) W
            (D.bounded.subset ((subset_closure.trans hWclos).trans (hRreg.trans inter_subset_left)))
            p c C δ N hp hc hC hδ hN γ a
            (smoothPositiveWeight_contDiffOn_regular D γ hγ W
              ((subset_closure.trans hWclos).trans (hRreg.trans inter_subset_left)))
            (haR.mono (subset_closure.trans hWclos)) hlo hhi halo hahi (x,y) = H (x,y))

 theorem singular_weighted_Green_source_theorem :
    singularWeightedGreenConclusions D hp hp2 γ a hγ haCont R hR hRreg haR := by
  unfold singularWeightedGreenConclusions
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact actualSingularSource_isSolution D hp hp2 γ a hγ haCont
  · exact fun F U hU => ((exists_singular_source_operator_of_continuous_background D hp hp2 γ a hγ haCont).choose_spec.1 F).2.1 U hU
  · exact actualSingularSource_value_symmetry D hp hp2 γ a hγ haCont
  · exact actualSingularKernelSourcePotential_ae_true_inverse D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularKernelSourcePotential_tested D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenKernel_source_rows_integrable_ae D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularKernelSourcePotential_weighted_pairing D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenKernel_smooth D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenKernel_symmetric D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenKernel_locallyIntegrable_joint D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenDistribution_apply D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenKernel_first_product_equation D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenKernel_second_product_equation D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenDistribution_both_product_equations D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenDistribution_both_native_operator_equations D hp hp2 γ a hγ haCont R hR hRreg haR
  · exact actualSingularGreenKernel_comparison_on_every_regular_window D hp hp2 γ a hγ haCont R hR hRreg haR

end WeightedCalderon.SingularSource
end
