module
public import ActualSuperquadraticCompactAccessibleReadout
public import ExteriorInteriorH1Gluing
public import CutoffReadoutLocality
public import SourceExtension

/-! Genuine completed p>2 interior/exterior H1 coupling.
For the SAME M and physical boundary lift used by actual DATA, construct
one ambient H1 readout and one actual compact real cutoff equal to one on an OPEN neighbourhood of ANY prescribed compact accessible K containing the ENTIRE frontier,
neighbourhood of the entire frontier, one actual H01(D) correction map,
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

theorem exists_actual_superquadratic_compact_interface_H1_coupling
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
          ∀ (u : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))))
            (z : M.toSubmodule),
            restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1))))
              (G (u,z)) = (u : HkSpaceOn (m+1) 1 (O : Set (Space (m+1)))) ∧
            restrictCLM D.carrier.isOpen.measurableSet
              (subset_univ (D.carrier : Set (Space (m+1)))) (G (u,z)) =
              compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
                (physicalHilbertLifting D
                  (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (Space (m+1)))) u)) +
              (T z : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) := by
  dsimp only
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
  let e : SmoothTest D.carrier →ₗ[ℝ] M.toSubmodule :=
    testEmbedding D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
  have he : DenseRange e := testEmbedding_denseRange D b.upper hp b.upper_nonneg γ a
    b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
  have hKRoom : K⊆U∩(Dhat.carrier : Set (Space (m+1))) :=
    fun _ hx => ⟨hKU hx,hKhat hx⟩
  obtain ⟨δ,V,hV,I,hδ,hKV,hVU,hVc,hVA,hband,hi,_hBound,hRep,_hCoherence⟩ :=
    exists_actual_superquadratic_compact_accessible_H1_representative D hp γ a hγ ha
      K hK hKA (U∩(Dhat.carrier : Set (Space (m+1))))
        (hU.inter Dhat.carrier.isOpen) hKRoom
  have hΓV : frontier (D.carrier : Set (Space (m+1)))⊆V := hΓK.trans hKV
  obtain ⟨χ,W,hχ,hχc,hχV,hW,hKW,hWV,hone,hrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K V hK hV hKV
  have hΓW : frontier (D.carrier : Set (Space (m+1)))⊆W := hΓK.trans hKW
  have hχzero : EqOn χ (fun _ => 0) (frontier (Dhat.carrier : Set (Space (m+1)))) := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hin := (hVU (hχV hs)).2
    rw [Dhat.carrier.isOpen.frontier_eq] at hx
    exact hx.2 hin
  have hΓO : frontier (D.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
    rw [hFront]
    exact subset_union_left
  have hDO : Disjoint (D.carrier : Set (Space (m+1))) (O : Set (Space (m+1))) := by
    apply Set.disjoint_left.mpr
    intro x hxD hxO
    rw [hExterior] at hxO
    exact hxO.2 (subset_closure hxD)
  let ψ : Friedrichs.NativeTest (m+1) := ⟨χ,hχ,hχc,subset_univ _⟩
  let T := cutoffReadoutH10 D V hV ψ hχV e he I hi
  let H := exteriorInteriorGlobalH1Gluing D O hΓO
    (frontier (Dhat.carrier : Set (Space (m+1)))) isClosed_frontier.measurableSet
    hFront.subset χ hχ hχc hχzero (hone.mono hΓW)
  let P : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) ×
      M.toSubmodule) →L[ℝ]
      (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) ×
        Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (T.comp (ContinuousLinearMap.snd ℝ _ _))
  let G := H.comp P
  refine ⟨δ,V,hV,I,χ,hχ,hχc,W,hW,hδ,hKV,hΓV,hVU,hVc,hVA,hband,hi,
    hχV,hKW,hΓW,hWV,hone,hχzero,T,?_,?_,G,?_⟩
  · intro z
    exact cutoffReadoutH10_base D V hV ψ hχV e he I hi z
  · intro z
    let Q : Opens (Space (m+1)) :=
      ⟨(D.carrier : Set (Space (m+1)))∩W,D.carrier.isOpen.inter hW⟩
    have hQD : (Q : Set (Space (m+1)))⊆D.carrier := inter_subset_left
    have hQV : (Q : Set (Space (m+1)))⊆V :=
      inter_subset_right.trans hWV
    exact ⟨(hRep z).1,(hRep z).2,
      cutoffReadoutH10_gradient_on_one D V hV ψ hχV e he I hi Q hQD hQV
        (hone.mono inter_subset_right) z⟩
  · intro u z
    exact ⟨exteriorInteriorGlobalH1Gluing_exterior D O hΓO
        (frontier (Dhat.carrier : Set (Space (m+1)))) isClosed_frontier.measurableSet
        hFront.subset χ hχ hχc hχzero (hone.mono hΓW) hDO u (T z),
      exteriorInteriorGlobalH1Gluing_interior D O hΓO
        (frontier (Dhat.carrier : Set (Space (m+1)))) isClosed_frontier.measurableSet
        hFront.subset χ hχ hχc hχzero (hone.mono hΓW) hDO u (T z)⟩

end WeightedCalderon.PhysicalExterior
