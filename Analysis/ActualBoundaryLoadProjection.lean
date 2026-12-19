module
public import RefinedBoundaryWindow
public import WeightedBoundarySourceProjection

/-! Raw physical-data specialization of the true boundary load/projection
identity. Closure continuity and smooth positive weight construct the
numerical bounds; genuine accessibility and local H1 construction produce
the observation before every ambient smooth boundary lift. No H1 readout,
source cancellation, projection or physical trace certificate is input.
Smooth-SPD agreement on the true physical collar remains explicit. This
is the weighted variational half of the later DN inverse-difference
formula, not yet its Gauss--Green/conormal identification.
New proof assembly: Codex AI; prior attributed
actual source/window, geometry and physical fractional trace proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.Accessibility
open scoped ENNReal InnerProductSpace Sobolev Distributions ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

 theorem ContinuousSourceBounds.field_upper_ae
    {D : SmoothBoundedDomain (m+1)} {γ : Space (m+1) → ℝ} {a : Space (m+1) → Space (m+1)}
    (b : ContinuousSourceBounds D p γ a) :
    ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤b.radius := by
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact b.field_upper_point x hx

variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "bounds" => actualContinuousSourceBounds D p γ a hγ haCont
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  (bounds).upper hp (bounds).upper_nonneg γ a (bounds).weight_measurable
  (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
local notation "etest" => testEmbedding D (bounds).upper hp (bounds).upper_nonneg γ a
  (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
local notation "E" => boundedH1WeightedGradient D (bounds).upper (bounds).radius hp
  (bounds).upper_nonneg (bounds).radius_pos.le γ a (bounds).weight_measurable
  (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).field_upper_ae

 theorem exists_actual_common_collar_physical_boundary_load_projection
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (B : Set (Space (m+1))) (hB : IsCompact B)
    (hBB : B ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hBne : ∀ x ∈ B,a x ≠ 0) (hBU : B ⊆ U) :
    ∃ (δ : ℝ) (V : Set (Space (m+1))),0 < δ ∧
      ∃ hV : IsOpen V,B ⊆ V ∧ V ⊆ U ∧ IsCompact (closure V) ∧
        closure V ⊆ exteriorAccessible D.carrier a ∧
        (∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,δ ≤ ‖a x‖) ∧
        ∃ (I : (M).toSubmodule →L[ℝ] H¹(V))
          (hi : ∀ φ : SmoothTest D.carrier,I (etest φ)=testRestriction D V hV φ),
          let T := windowSourceOperator D (bounds).upper hp (bounds).upper_nonneg γ a
            (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp V I
          ∀ φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
            tsupport φ.toFun ⊆ V → tsupport ψ.toFun ⊆ V →
            superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius
              (bounds).upper_nonneg (bounds).radius_pos.le γ a (bounds).weight_measurable
              (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).field_upper_ae
              (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
              (physicalFractionalTraceTwo D (compactBoundaryLift D ψ)) =
              ⟪E (compactBoundaryLift D φ),E (compactBoundaryLift D ψ)⟫_ℝ -
                ⟪T (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ),
                  T (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG ψ)⟫_ℝ := by
  obtain ⟨δ,V,hδ,hV,hBV,hVU,hVc,hVA,hwindow,I,hi⟩ :=
    exists_actual_boundary_window_inside_collar D hp γ a hγ haCont B hB hBB hBne U hU hBU
  have hmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i := by
    intro x hx i j
    exact congrFun (congrFun (hGmatch ⟨hx.1,hVU hx.2⟩) i) j
  refine ⟨δ,V,hδ,hV,hBV,hVU,hVc,hVA,hwindow,I,hi,?_⟩
  dsimp only
  intro φ ψ hφ hψ
  exact actual_physical_boundary_form_eq_lift_minus_source D (bounds).upper (bounds).radius hp
    (bounds).upper_nonneg (bounds).radius_pos.le γ a (bounds).weight_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).field_upper_ae
    G hG V hV hmatch I hi φ ψ hφ hψ

end WeightedCalderon.SuperquadraticSource
