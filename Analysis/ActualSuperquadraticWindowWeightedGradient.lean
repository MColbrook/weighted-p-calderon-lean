module
public import ActualSuperquadraticGreenWindowData
public import ActualSuperquadraticRegularInteriorField
public import SuperquadraticUnionH1
/-! The literal weighted gradient of the SAME stored compact-window gluing.
Compact accessible source geometry constructs the genuine on-test H1 map;
the stored graph reading then identifies the actual global gradient on the
entire interior source room. No window/source/kernel is reselected.
Codex AI; the attributed anchored union completion
and true Hilbert lift gradient proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.Accessibility WeightedCalderon.ExteriorHilbert
open Set MeasureTheory TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

theorem SuperquadraticCompactGreenWindow.weighted_gradient
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hp : 2<p) (γ : X→ℝ) (a : X→X)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X))
    (T : Set X) (g : CalderonN.MetricField (m+1)) (K : Set X)
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K)
    (u : partialDirichletH1 O (frontier (Dhat.carrier : Set X)))
    (z : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule) :
    (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (w.gluing (u,z)) x))
      =ᵐ[SobolevSpace.domainMeasure (m+1) ((D.carrier : Set X)∩w.sourceRoom)]
        fun x => actualSuperquadraticBoundaryLift D hp γ a hγ ha
          (exteriorInnerTrace D O (frontier (Dhat.carrier : Set X)) u) x+z.val x := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let Q : Opens X := ⟨(D.carrier : Set X)∩w.sourceRoom,
    D.carrier.isOpen.inter w.sourceRoom.isOpen⟩
  have hQD : (Q : Set X)⊆D.carrier := inter_subset_left
  have hQW : (Q : Set X)⊆w.sourceRoom := inter_subset_right
  have hCQ : closure (Q : Set X)⊆closure (w.sourceRoom : Set X) :=
    closure_mono hQW
  have hQc : IsCompact (closure (Q : Set X)) :=
    w.compactSource.of_isClosed_subset isClosed_closure hCQ
  have hQA : closure (Q : Set X)⊆exteriorAccessible D.carrier a :=
    hCQ.trans w.accessibleSource
  obtain ⟨δ,hδ,U,hU,hWU,hFloor⟩ :=
    exists_uniform_regular_band_neighborhood D.carrier a
      (closure (w.sourceRoom : Set X)) w.compactSource
      (w.accessibleSource.trans
        (exteriorAccessible_subset_regularNeighborhood D.carrier a))
  have hBand : ∀ x∈(D.carrier : Set X)∩(Q : Set X),δ≤‖a x‖ :=
    fun x hx => hFloor x ⟨hx.1,hWU (subset_closure (hQW hx.2))⟩
  let I := localH1Representative D b.upper hp b.upper_nonneg γ a
    b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
    (Q : Set X) Q.isOpen
  have hi (φ : SmoothTest D.carrier) :
      I (testEmbedding D b.upper hp b.upper_nonneg γ a b.weight_measurable
        b.weight_nonneg b.weight_upper b.field_memLp φ) =
        testRestriction D (Q : Set X) Q.isOpen φ :=
    union_localH1Representative_on_test D b.lower b.upper b.radius δ hp
      b.lower_pos b.upper_nonneg b.radius_pos hδ γ a
      b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
      b.field_memLp b.weight_lower_point b.weight_upper_point b.field_upper_point
      (Q : Set X) Q.isOpen hQc hQA hBand φ
  have hRead := w.reading Q hQD hQW I hi u z
  have hField := actual_superquadratic_regular_pair_weighted_gradient
    D hp γ a hγ ha O Q (frontier (Dhat.carrier : Set X)) hQD I hi u z
  have hRestrict := wkpGradientCLM_restrictCLM_ae Q.isOpen.measurableSet
    (subset_univ (Q : Set X)) (w.gluing (u,z))
  rw [hRead] at hRestrict
  filter_upwards [hField,hRestrict] with x hf hr
  exact (congrArg (tensorSqrt p (γ x) (a x)) hr.symm).trans hf

end WeightedCalderon.PhysicalExterior
