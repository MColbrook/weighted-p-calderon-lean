module
public import ActualSuperquadraticCompactRegularReadout
public import BoundaryJoinedSource
public import SmoothSourceCoherence
/-! Compact ACCESSIBLE local H1 readouts of the SAME original DATA weighted completion on
EVERY compact subset of the actual exterior-accessible open set, including original frontier points and interior regular caps. Bounds, regular
windows and readouts are constructed before all completed states. Restriction
compatibility with EVERY other genuine readout follows from the true dense
smooth-test core. These readouts apply to arbitrary coupled-state M vectors;
no canonical zero-boundary source inverse is substituted for a coupled source.
Codex AI; adaptation of Root actual compact-regular readout with the broader proved accessible-window premise; attributed anchored union estimates, dense test extension,
actual weighted-gradient/zero-exterior and genuine restriction proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.Accessibility WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "X" => Space (m+1)
local notation "b" => actualContinuousSourceBounds D p γ a hγ ha
local notation "M" => actualSuperquadraticInteriorSpace D hp γ a hγ ha
local notation "e" => testEmbedding D (b).upper hp (b).upper_nonneg γ a
  (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp

theorem exists_actual_superquadratic_compact_accessible_H1_representative
    (K : Set X) (hK : IsCompact K)
    (hKA : K⊆exteriorAccessible D.carrier a)
    (U : Set X) (hU : IsOpen U) (hKU : K⊆U) :
    ∃ (δ : ℝ) (V : Set X) (hV : IsOpen V)
      (I : (M).toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 V),
      0<δ ∧ K⊆V ∧ V⊆U ∧ IsCompact (closure V) ∧
      closure V⊆exteriorAccessible D.carrier a ∧
      (∀ x∈(D.carrier : Set X)∩V,δ≤‖a x‖) ∧
      (∀ φ : SmoothTest D.carrier,I (e φ)=testRestriction D V hV φ) ∧
      (∃ B : ℝ,0<B ∧ ∀ z : (M).toSubmodule,‖I z‖≤B*‖z‖) ∧
      (∀ z : (M).toSubmodule,
        (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (I z) x))
          =ᵐ[volume.restrict ((D.carrier : Set X)∩V)] (z.val : X → X) ∧
        ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) V,
          x∉D.carrier → wkpBaseCoordinateCLM (I z) x=0) ∧
      ∀ (W : Set X) (hW : IsOpen W)
        (J : (M).toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 W),
        (∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D W hW φ) →
        ∀ z : (M).toSubmodule,
          restrictCLM (hV.inter hW).measurableSet
              (inter_subset_left : V∩W⊆V) (I z) =
            restrictCLM (hV.inter hW).measurableSet
              (inter_subset_right : V∩W⊆W) (J z) := by
  obtain ⟨δ,hδ,V0,hV0,hKV0,hV0c,hV0A,hFloor0⟩ :=
    exists_compact_exterior_accessible_window D.carrier a K hK hKA
  let V := V0∩U
  have hV : IsOpen V := hV0.inter hU
  have hCV0 : closure V⊆closure V0 := closure_mono inter_subset_left
  have hVc : IsCompact (closure V) :=
    hV0c.of_isClosed_subset isClosed_closure hCV0
  have hVA : closure V⊆exteriorAccessible D.carrier a := hCV0.trans hV0A
  have hFloor : ∀ x∈(D.carrier : Set X)∩V,δ≤‖a x‖ :=
    fun x hx => hFloor0 x ⟨hx.1,hx.2.1⟩
  let I := localH1Representative D (b).upper hp (b).upper_nonneg γ a
    (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp V hV
  have hi (φ : SmoothTest D.carrier) : I (e φ)=testRestriction D V hV φ :=
    union_localH1Representative_on_test
      D (b).lower (b).upper (b).radius δ hp (b).lower_pos (b).upper_nonneg (b).radius_pos hδ γ a
      (b).weight_measurable (b).field_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp
      (b).weight_lower_point (b).weight_upper_point (b).field_upper_point V hV hVc hVA hFloor φ
  have hBound := exists_union_localH1Representative_norm_bound
    D (b).lower (b).upper (b).radius δ hp (b).lower_pos (b).upper_nonneg (b).radius_pos hδ γ a
    (b).weight_measurable (b).field_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp
    (b).weight_lower_point (b).weight_upper_point (b).field_upper_point V hV hVc hVA hFloor
  refine ⟨δ,V,hV,I,hδ,(fun x hx => ⟨hKV0 hx,hKU hx⟩),inter_subset_right,
    hVc,hVA,hFloor,hi,hBound,?_,?_⟩
  · intro z
    exact ⟨representative_weighted_gradient D (b).upper hp (b).upper_nonneg γ a
        (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp V hV I hi z,
      representative_zero_outside D (b).upper hp (b).upper_nonneg γ a
        (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp V hV I hi z⟩
  · intro W hW J hj z
    exact actual_superquadratic_H1_readout_coherence D hp γ a hγ ha V W hV hW I J hi hj z

end WeightedCalderon.PhysicalExterior
