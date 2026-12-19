module
public import ActualSuperquadraticCollarRepresentative
public import ActualSuperquadraticCompactH1Coupling
public import ActualSuperquadraticGluedGradient
public import ExteriorInteriorH1Gluing
public import CutoffReadoutLocality
public import SourceExtension

/-! Genuine completed p>2 physical H1 interface, INCLUDING the exact weighted gradient.
The actual global H1 gluing field satisfies A^(1/2) grad G = K q + z on a true
OPEN window covering any prescribed compact accessible K containing the whole frontier, for the SAME literal DATA tensor lift K.
Genuine completed p>2 interior/exterior H1 coupling.
For the SAME M and physical boundary lift used by actual DATA, construct
one ambient H1 readout, one compact real cutoff equal to one on an OPEN
neighbourhood of ALL K, one actual H01(D) correction map,
and one bounded GLOBAL H1 gluing operator BEFORE ALL completed pairs.
The completed representative/tensor gradient/zero exterior identities are
proved by the reused source-selected dense-test construction. The actual
physical enlarged domain/exterior geometry is explicit and is provided by
the already checked source-only normal factory. No completion readout,
zero trace or gluing certificate is an input.
This does not yet assert the weak physical interface PDE or Green kernel.
Codex AI; existing anchored completion, actual
physical trace/lift, zero extension and smooth cutoff proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.Accessibility
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_superquadratic_compact_weighted_H1_interface
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1))) ∪
        frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 2<p) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hΓK : frontier (D.carrier : Set (Space (m+1)))⊆K)
    (hKA : K⊆exteriorAccessible D.carrier a)
    (hKU : K⊆U) (hKhat : K⊆Dhat.carrier) :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
    let e := testEmbedding D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
    ∃ (δ : ℝ) (V : Set (Space (m+1))) (hV : IsOpen V)
      (I : M.toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 V)
      (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (W : Set (Space (m+1))) (hW : IsOpen W),
      0<δ ∧ K⊆V ∧ frontier (D.carrier : Set (Space (m+1)))⊆V ∧
      V⊆U∩(Dhat.carrier : Set (Space (m+1))) ∧ IsCompact (closure V) ∧
      closure V⊆exteriorAccessible D.carrier a ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩V,δ≤‖a x‖) ∧
      (∀ φ : SmoothTest D.carrier,I (e φ)=testRestriction D V hV φ) ∧
      tsupport χ⊆V ∧ K⊆W ∧ frontier (D.carrier : Set (Space (m+1)))⊆W ∧ W⊆V ∧
      EqOn χ (fun _ => 1) W ∧
      EqOn χ (fun _ => 0) (frontier (Dhat.carrier : Set (Space (m+1)))) ∧
      ∃ T : M.toSubmodule →L[ℝ]
          Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        (∀ z : M.toSubmodule,
          (wkpBaseCoordinateCLM (T z :
            HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) : Space (m+1) → ℝ)
            =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
              fun x => χ x*wkpBaseCoordinateCLM (I z) x) ∧
        (∀ z : M.toSubmodule,
          (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (I z) x))
            =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩V)]
              (z.val : Space (m+1) → Space (m+1)) ∧
          (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) V,
            x∉D.carrier → wkpBaseCoordinateCLM (I z) x=0) ∧
          (wkpGradientCLM (T z :
              HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) :
            Space (m+1) → Space (m+1))
            =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩W)]
              wkpGradientCLM (I z)) ∧
        ∃ G : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) ×
            M.toSubmodule) →L[ℝ] HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))),
          (∀ (u : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))))
            (z : M.toSubmodule),
            restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1))))
              (G (u,z)) = (u : HkSpaceOn (m+1) 1 (O : Set (Space (m+1)))) ∧
            restrictCLM D.carrier.isOpen.measurableSet
              (subset_univ (D.carrier : Set (Space (m+1)))) (G (u,z)) =
              compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
                (physicalHilbertLifting D
                  (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (Space (m+1)))) u)) +
              (T z : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))) ∧
          ∀ (u : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))))
            (z : M.toSubmodule),
            (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
              =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩W)]
                fun x => actualSuperquadraticBoundaryLift D hp γ a hγ ha
                  (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (Space (m+1)))) u) x+
                  (z.val : Space (m+1) → Space (m+1)) x := by
  dsimp only
  obtain ⟨δ,V,hV,I,χ,hχ,hχc,W,hW,hδ,hKV,hΓV,hVU,hVc,hVA,hband,hi,
    hχV,hKW,hΓW,hWV,hone,hχzero,T,hTbase,hRep,G,hG⟩ :=
    exists_actual_superquadratic_compact_interface_H1_coupling D Dhat O hClosure hExterior
      hFront hp γ a hγ ha hne U hU K hK hΓK hKA hKU hKhat
  refine ⟨δ,V,hV,I,χ,hχ,hχc,W,hW,hδ,hKV,hΓV,hVU,hVc,hVA,hband,hi,
    hχV,hKW,hΓW,hWV,hone,hχzero,T,hTbase,hRep,G,hG,?_⟩
  intro u z
  let Q : Opens (Space (m+1)) :=
    ⟨(D.carrier : Set (Space (m+1)))∩W,D.carrier.isOpen.inter hW⟩
  have hQD : (Q : Set (Space (m+1)))⊆D.carrier := inter_subset_left
  have hQDV : (Q : Set (Space (m+1)))⊆(D.carrier : Set (Space (m+1)))∩V :=
    fun _ hx => ⟨hx.1,hWV hx.2⟩
  have hI := ae_restrict_of_ae_restrict_of_subset hQDV (hRep z).1
  exact actual_superquadratic_glued_weighted_gradient D hp γ a hγ ha χ hχ hχc
    Q hQD (hone.mono inter_subset_right) V (I z)
    (T z : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) (G (u,z))
    (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (Space (m+1)))) u)
    z.val (hRep z).2.2 hI (hG u z).2

end WeightedCalderon.PhysicalExterior
