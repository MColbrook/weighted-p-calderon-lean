module
public import PhysicalRegularInteriorReadout
public import ActualSuperquadraticCollarRepresentative
public import ActualSuperquadraticTensorLift
/-! The genuine local H1 readout of the SAME superquadratic coupled state has
the exact actual DATA weighted gradient on every regular interior room.
This extends the interior observation, rather than promoting a collar cutoff
extension. The on-test identity and weighted field are proved from dense actual
tests and the real Hilbert boundary lift. Codex AI.
Earlier anchored representative, dense weighted-gradient and tensor-lift
attributions are retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "b" => actualContinuousSourceBounds D p γ a hγ ha
local notation "M" => actualSuperquadraticInteriorSpace D hp γ a hγ ha
local notation "e" => testEmbedding D (b).upper hp (b).upper_nonneg γ a
  (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp

theorem actual_superquadratic_regular_pair_on_test
    (O V : Opens (Space (m+1)))
    [Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1))) (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (I : (M).toSubmodule→L[ℝ] H1SpaceOn (m+1) (V : Set (Space (m+1))))
    (hI : ∀ φ : SmoothTest D.carrier,
      I (e φ)=testRestriction D (V : Set (Space (m+1))) V.isOpen φ)
    (φ : SmoothTest D.carrier) :
    physicalRegularInteriorPairReadout D O V S hVD (M).toSubmodule I (0,e φ) =
      testRestriction D (V : Set (Space (m+1))) V.isOpen φ := by
  rw [physicalRegularInteriorPairReadout_apply]
  have ht : exteriorInnerTrace D O S (0 : partialDirichletH1 O S)=0 :=
    (exteriorInnerTrace D O S).map_zero
  rw [ht,(physicalHilbertLifting D).map_zero,
    (restrictCLM V.isOpen.measurableSet hVD).map_zero,zero_add,hI]

theorem actual_superquadratic_regular_pair_weighted_gradient
    (O V : Opens (Space (m+1)))
    [Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1))) (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (I : (M).toSubmodule→L[ℝ] H1SpaceOn (m+1) (V : Set (Space (m+1))))
    (hI : ∀ φ : SmoothTest D.carrier,
      I (e φ)=testRestriction D (V : Set (Space (m+1))) V.isOpen φ)
    (u : partialDirichletH1 O S) (z : (M).toSubmodule) :
    (fun x => tensorSqrt p (γ x) (a x)
      (wkpGradientCLM (physicalRegularInteriorPairReadout D O V S hVD
        (M).toSubmodule I (u,z)) x))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))]
        fun x => actualSuperquadraticBoundaryLift D hp γ a hγ ha
          (exteriorInnerTrace D O S u) x+z.val x := by
  let F := exteriorInnerTrace D O S u
  let L := physicalHilbertLifting D F
  let LR := restrictCLM V.isOpen.measurableSet hVD L
  have hL := wkpGradientCLM_restrictCLM_ae V.isOpen.measurableSet hVD L
  have hR := representative_weighted_gradient D (b).upper hp (b).upper_nonneg γ a
    (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp
    (V : Set (Space (m+1))) V.isOpen I hI z
  have hDV : (D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1)))=
      (V : Set (Space (m+1))) := inter_eq_right.mpr hVD
  rw [hDV] at hR
  have hK := ae_restrict_of_ae_restrict_of_subset hVD
    (actualSuperquadraticBoundaryLift_apply_ae D hp γ a hγ ha F)
  have hAdd := Lp.coeFn_add (wkpGradientCLM LR) (wkpGradientCLM (I z))
  filter_upwards [hL,hR,hK,hAdd] with x hl hr hk hadd
  have hgrad :
      wkpGradientCLM (physicalRegularInteriorPairReadout D O V S hVD
        (M).toSubmodule I (u,z)) x = wkpGradientCLM L x+wkpGradientCLM (I z) x := by
    rw [physicalRegularInteriorPairReadout_apply,map_add]
    exact hadd.trans (congrArg₂ (fun v w : Space (m+1) => v+w) hl rfl)
  calc
    _ = tensorSqrt p (γ x) (a x)
        (wkpGradientCLM L x+wkpGradientCLM (I z) x) :=
      congrArg (tensorSqrt p (γ x) (a x)) hgrad
    _ = tensorSqrt p (γ x) (a x) (wkpGradientCLM L x)+
        tensorSqrt p (γ x) (a x) (wkpGradientCLM (I z) x) :=
      map_add (tensorSqrt p (γ x) (a x)) _ _
    _ = _ := congrArg₂ (fun v w : Space (m+1) => v+w) hk.symm hr

end WeightedCalderon.PhysicalExterior
