module
public import SingularFullBoundaryRegularCutoff
public import BoundaryJoinedBackgroundBounds

/-! The actual intrinsic singular physical quadratic DATA form on an
entire noncritical physical frontier. Actual compact geometry selects a
regular lift before every boundary datum. Its singular projection form
is proved equal to EVERY genuine whole-frontier cutoff form, independently
of its wider support and positive band. The canonical choice uses a proved
existence theorem, not an inverse, energy or cutoff-independence certificate.
No global singular tensor upper bound is assumed. Actual original weight,
closure-continuous field and boundary nonvanishing remain explicit.
New Codex AI assembly; attributed canonical source,
physical trace, AE finite energy and Hilbert projection proofs retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set TopologicalSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_actual_singular_intrinsic_data_form
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0) :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    ∃ Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2),
      ∀ (δ : ℝ) (hδ : 0<δ) (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
        (∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ.toFun → δ≤‖a x‖) →
        (∀ x∈frontier (D.carrier : Set (Space (m+1))),χ.toFun x=1) →
        Q=regularPhysicalBoundaryForm D hp hp2 b.upper δ b.upper_nonneg hδ γ a
          b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
          χ.toFun χ.contDiff χ.hasCompactSupport := by
  dsimp only
  let b := actualContinuousSourceBounds D p γ a hγ ha
  obtain ⟨δ₀,V,hδ₀,hV,hBV,hband,χ₀,hχV,hone₀,hwindow₀,hId⟩ :=
    exists_singular_full_boundary_regular_cutoff D a ha hne
  refine ⟨regularPhysicalBoundaryForm D hp hp2 b.upper δ₀ b.upper_nonneg hδ₀ γ a
    b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
    χ₀.toFun χ₀.contDiff χ₀.hasCompactSupport,?_⟩
  intro δ hδ χ hwindow hone
  exact regularPhysicalBoundaryForm_eq_of_one_on_frontier_ae D hp hp2 b.upper δ₀ δ
    b.upper_nonneg hδ₀ hδ γ a b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
    χ₀.toFun χ.toFun χ₀.contDiff χ.contDiff χ₀.hasCompactSupport χ.hasCompactSupport
    hwindow₀ hwindow hone₀ hone

def actualSingularDataForm
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0) :
    BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  Classical.choose (exists_actual_singular_intrinsic_data_form D hp hp2 γ a hγ ha hne)

theorem actualSingularDataForm_eq_regular
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (δ : ℝ) (hδ : 0<δ) (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ.toFun → δ≤‖a x‖)
    (hone : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χ.toFun x=1) :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    actualSingularDataForm D hp hp2 γ a hγ ha hne=
      regularPhysicalBoundaryForm D hp hp2 b.upper δ b.upper_nonneg hδ γ a
        b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
        χ.toFun χ.contDiff χ.hasCompactSupport := by
  exact Classical.choose_spec
    (exists_actual_singular_intrinsic_data_form D hp hp2 γ a hγ ha hne) δ hδ χ hwindow hone

end WeightedCalderon.SingularSource
