module
public import SingularPhysicalDNResolvent
public import SingularCanonicalSourceIdentification
public import BoundaryJoinedBackgroundBounds
public import BoundaryExteriorAccessibility
public import SourceExtension

/-! RAW physical singular/common-SPD DN resolvent on an actual boundary
collar. Smooth positive weight and true fixed-field closure continuity
construct all numerical data; actual boundary geometry constructs a
uniform noncritical window and one true cutoff before every lift. Actual
constrained H10 uniqueness identifies the completion-adjoint inverse
with the SAME canonical singular physical source used by the Green
construction. No global upper singular tensor, critical-nullity,
readout, source-cancellation or physical-DN certificate is supplied.
New assembly Codex AI; attributed true source,
trace, compact collar and singular completion proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open WeightedCalderon.Accessibility WeightedCalderon.SuperquadraticSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "bounds" => actualContinuousSourceBounds D p γ a hγ ha

 theorem exists_actual_singular_common_collar_physical_DN_resolvent
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (B : Set (Space (m+1))) (hB : IsCompact B)
    (hBB : B ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hBne : ∀ x ∈ B,a x ≠ 0) (hBU : B ⊆ U) :
    ∃ (δ : ℝ) (V : Set (Space (m+1))),∃ hδ : 0<δ,
      ∃ hV : IsOpen V,B ⊆ V ∧ V ⊆ U ∧
      (∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,δ≤‖a x‖) ∧
      ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
        (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (P : Set (Space (m+1))),
        IsOpen P ∧ B ⊆ P ∧ P ⊆ V ∧ tsupport χ.toFun ⊆ V ∧ EqOn χ.toFun (fun _ => 1) P ∧
        let S1 := actualSingularSource D hp hp2 γ a hγ ha
        let S0 := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
          (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
        let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
        ∀ φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport φ.toFun ⊆ P → tsupport ψ.toFun ⊆ P →
          Integrable (fun x => F φ x*(baseCoordCLM (S1 (F ψ)) x-baseCoordCLM (S0 (F ψ)) x))
            (domainMeasure D.carrier) ∧
          regularPhysicalBoundaryForm D hp hp2 (bounds).upper δ (bounds).upper_nonneg hδ γ a
            (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg (bounds).weight_upper
            χ.toFun χ.contDiff χ.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
            (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))-
            matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
              (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
              (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))=
            -(∫ x,F φ x*(baseCoordCLM (S1 (F ψ)) x-baseCoordCLM (S0 (F ψ)) x) ∂domainMeasure D.carrier) := by
  have hBA : B ⊆ exteriorAccessible D.carrier a := fun x hx =>
    boundary_mem_exteriorAccessible D a ha x (hBB hx) (hBne x hx)
  obtain ⟨δ,hδ,V0,hV0,hBV0,_hVc0,_hVA0,hband0⟩ :=
    exists_compact_exterior_accessible_window D.carrier a B hB hBA
  let V := V0 ∩ U
  have hV : IsOpen V := hV0.inter hU
  have hBV : B ⊆ V := fun x hx => ⟨hBV0 hx,hBU hx⟩
  have hVU : V ⊆ U := inter_subset_right
  have hband (x : Space (m+1)) (hx : x ∈ (D.carrier : Set (Space (m+1))) ∩ V) : δ≤‖a x‖ :=
    hband0 x ⟨hx.1,hx.2.1⟩
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic D G hG 1
  obtain ⟨χ,P,hχ,hχc,hχV,hP,hBP,hPV,hχone,_hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact B V hB hV hBV
  let χ0 : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨χ,hχ,hχc,subset_univ _⟩
  have hGm : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i := by
    intro x hx i j
    exact congrArg (fun M => M i j) (hGmatch ⟨hx.1,hVU hx.2⟩)
  have hγlo : ∀ᵐ x ∂domainMeasure D.carrier,(bounds).lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (bounds).weight_lower_point x hx
  have haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤(bounds).radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (bounds).field_upper_point x hx
  refine ⟨δ,V,hδ,hV,hBV,hVU,hband,α,hA,χ0,P,hP,hBP,hPV,hχV,hχone,?_⟩
  dsimp only
  intro φ ψ hφ hψ
  have hres := singular_physical_DN_resolvent_identity D hp hp2 (bounds).lower (bounds).radius
    (bounds).lower_pos (bounds).radius_pos γ a (bounds).weight_measurable (bounds).field_measurable hγlo haBound
    G hG V hGm hA (bounds).upper (bounds).upper_nonneg (bounds).weight_upper
    δ hδ hband χ0 hχV φ ψ (hφ.trans hPV) (hψ.trans hPV)
    (fun x hx => hχone (hφ hx)) (fun x hx => hχone (hψ hx))
  have hid := actualSingularSource_eq_h10Representative_source D hp hp2 (bounds).lower (bounds).radius
    (bounds).lower_pos (bounds).radius_pos γ a (bounds).weight_measurable (bounds).field_measurable hγlo haBound
    hγ ha (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG ψ)
  have hval : valueMap D hp hp2 (bounds).lower (bounds).radius (bounds).lower_pos (bounds).radius_pos
      γ a (bounds).weight_measurable (bounds).field_measurable hγlo haBound
      (sourceOperator D hp hp2 (bounds).lower (bounds).radius (bounds).lower_pos (bounds).radius_pos
        γ a (bounds).weight_measurable (bounds).field_measurable hγlo haBound
          (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG ψ))=
      baseCoordCLM (actualSingularSource D hp hp2 γ a hγ ha
        (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG ψ)) :=
    congrArg (fun z => baseCoordCLM z) hid.symm
  rw [hval] at hres
  exact hres

end WeightedCalderon.SingularSource
