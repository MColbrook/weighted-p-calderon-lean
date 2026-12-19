module
public import SmoothBoundaryLiftEquation
public import WindowFullSource
public import FractionalTraceOperator

/-! Actual weighted source correction of a smooth boundary lift equals
the true Hilbert projection defining its physical DN form. The load is
the CONSTRUCTED smooth-SPD negative divergence and its compact-test
pairing is PROVED from true collar coefficient equality. Actual weighted
test density identifies the canonical window source operator; no source
cancellation or projection certificate is assumed. The resulting exact
physical form is evaluated on actual fractional traces of the smooth
lifts, with the original same background/coefficients.
New proof assembly: Codex AI. Attributed actual
source adjoint/density, tensor and physical trace foundations reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C N : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)
variable (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
variable (V : Set (Space (m+1))) (hV : IsOpen V)
variable (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
  G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
variable (I : (WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha).toSubmodule →L[ℝ] H¹(V))
variable (hi : ∀ ψ : SmoothTest D.carrier,I (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha ψ)=
  testRestriction D V hV ψ)
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "emb" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "T" => windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
local notation "E" => (show H¹((D.carrier : Set (Space (m+1)))) →L[ℝ]
  Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))) from
  boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound)
local notation "load" => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG

 include hV hGmatch hi in
 theorem actual_boundary_load_source_eq_starProjection
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    (T (load φ)).val=(M).toSubmodule.starProjection (E (compactBoundaryLift D φ)) := by
  let P : (M).toSubmodule :=
    ⟨(M).toSubmodule.starProjection (E (compactBoundaryLift D φ)),
      Submodule.starProjection_apply_mem _ _⟩
  have hF := matrixBoundaryForcingLp_supported D G hG φ V hφ
  have hsame : P=T (load φ) := by
    apply form_element_unique_of_test_pairings D C hp hC γ a hγm hγnonneg hγC ha
    intro ψ
    have horth : ⟪E (compactBoundaryLift D φ)-P.val,(emb ψ).val⟫_ℝ=0 :=
      Submodule.starProjection_inner_eq_zero _ _ (emb ψ).property
    rw [inner_sub_left] at horth
    have hproj : ⟪P,emb ψ⟫_ℝ=⟪E (compactBoundaryLift D φ),(emb ψ).val⟫_ℝ :=
      (sub_eq_zero.mp horth).symm
    exact hproj.trans ((compactBoundaryLift_weighted_load_pairing D C N hp hC hN γ a
      hγm hγnonneg hγC ha haBound G hG V hGmatch φ hφ ψ).trans
      (window_source_equation_on_test D C hp hC γ a hγm hγnonneg hγC ha V hV I hi
        (load φ) hF ψ).symm)
  exact congrArg Subtype.val hsame.symm

 include hV hGmatch hi in
 theorem actual_boundary_lift_residual_eq_source_subtraction
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    HilbertAffine.residualProjection (M) (E (compactBoundaryLift D φ))=
      E (compactBoundaryLift D φ)-(T (load φ)).val := by
  rw [HilbertAffine.residualProjection_formula,
    actual_boundary_load_source_eq_starProjection D C N hp hC hN γ a hγm hγnonneg hγC ha haBound
      G hG V hV hGmatch I hi φ hφ]

 include hV hGmatch hi in
 theorem actual_physical_boundary_form_eq_lift_minus_source
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hφ : tsupport φ.toFun ⊆ V) (hψ : tsupport ψ.toFun ⊆ V) :
    superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγC ha haBound
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ)) =
      ⟪E (compactBoundaryLift D φ),E (compactBoundaryLift D ψ)⟫_ℝ -
        ⟪T (load φ),T (load ψ)⟫_ℝ := by
  have hform := superquadraticPhysicalBoundaryForm_extension D hp C N hC hN γ a
    hγm hγnonneg hγC ha haBound
    (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
    (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))
    (compactBoundaryLift D φ) (compactBoundaryLift D ψ)
    (physicalBoundaryValueTwo_fractionalTraceTwo D _).symm
    (physicalBoundaryValueTwo_fractionalTraceTwo D _).symm
  change _=⟪HilbertAffine.residualProjection (M) (E (compactBoundaryLift D φ)),
    E (compactBoundaryLift D ψ)⟫_ℝ at hform
  rw [actual_boundary_lift_residual_eq_source_subtraction D C N hp hC hN γ a hγm hγnonneg
    hγC ha haBound G hG V hV hGmatch I hi φ hφ,inner_sub_left] at hform
  have horth : ⟪E (compactBoundaryLift D ψ)-(T (load ψ)).val,(T (load φ)).val⟫_ℝ=0 := by
    rw [actual_boundary_load_source_eq_starProjection D C N hp hC hN γ a hγm hγnonneg
      hγC ha haBound G hG V hV hGmatch I hi ψ hψ]
    exact Submodule.starProjection_inner_eq_zero _ _ (T (load φ)).property
  rw [inner_sub_left] at horth
  have hc : ⟪(T (load φ)).val,E (compactBoundaryLift D ψ)⟫_ℝ=
      ⟪T (load φ),T (load ψ)⟫_ℝ := by
    exact (real_inner_comm _ _).trans ((sub_eq_zero.mp horth).trans (real_inner_comm _ _))
  exact hform.trans (congrArg (fun t : ℝ => ⟪E (compactBoundaryLift D φ),E (compactBoundaryLift D ψ)⟫_ℝ-t) hc)

end WeightedCalderon.SuperquadraticSource
