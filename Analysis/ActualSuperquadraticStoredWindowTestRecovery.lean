module
public import ActualSuperquadraticGreenWindowData
public import ActualSuperquadraticH10Embedding
public import GlobalPhysicalInterfaceTests
public import PhysicalBoundaryVolumeNull
public import ActualSuperquadraticRegularInteriorField
public import SuperquadraticUnionH1
/-! Every physical compact test has an admissible pair for the SAME stored window gluing. The genuine H10 difference and dense completion readout recover the actual interior graph; the actual exterior graph and null interface recover the entire window. No new gluing or inverse is selected. Attributed native graph, trace, H10 density/zero-extension and compact accessible readout proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace SobolevSpace.Trace.C1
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

theorem SuperquadraticCompactGreenWindow.test_recovery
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
    (hΓD : frontier (D.carrier : Set X)⊆frontier (O : Set X))
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (φ : TestFunctionOn (m+1) (univ : Set X))
    (hφ : tsupport φ.1.toFun⊆Dhat.carrier) :
    ∃ (u : partialDirichletH1 O (frontier (Dhat.carrier : Set X)))
      (z : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule),
      u.val=globalTestFunctionToDomainW1pLinear
        (m := m) (Ω := (O : Set X)) (2 : ENNReal) φ ∧
      actualSuperquadraticBoundaryLift D hp γ a hγ ha
          (exteriorInnerTrace D O (frontier (Dhat.carrier : Set X)) u)+z.val=
        actualSuperquadraticGradient D hp γ a hγ ha
          (restrictCLM D.carrier.isOpen.measurableSet (subset_univ (D.carrier : Set X))
            (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) ∧
      restrictCLM w.nativeWindow.room.isOpen.measurableSet
        (subset_univ (w.nativeWindow.room : Set X)) (w.gluing (u,z))=
      restrictCLM w.nativeWindow.room.isOpen.measurableSet
        (subset_univ (w.nativeWindow.room : Set X))
        (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ) := by
  classical
  let U := testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ
  let UD := restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set X)) U
  let u : partialDirichletH1 O (frontier (Dhat.carrier : Set X)) :=
    ⟨_,globalTest_mem_partialDirichlet_of_support Dhat O φ hφ⟩
  let F := exteriorInnerTrace D O (frontier (Dhat.carrier : Set X)) u
  let L := physicalHilbertLifting D F
  have htrace := physicalTrace_innerFractional_global D O hΓD U
  have hzH := (physicalTraceTwo_eq_iff_sub_mem_H10 D UD L).mp
    (htrace.trans (physicalTraceTwo_lifting D F).symm)
  let Z : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X) := ⟨UD-L,hzH⟩
  let z := actualSuperquadraticH10Embedding D hp γ a hγ ha Z
  have hzField :
      actualSuperquadraticBoundaryLift D hp γ a hγ ha F+z.val=
        actualSuperquadraticGradient D hp γ a hγ ha UD := by
    rw [actualSuperquadraticBoundaryLift_eq_gradient_lifting]
    change actualSuperquadraticGradient D hp γ a hγ ha L+
      actualSuperquadraticGradient D hp γ a hγ ha (UD-L)=_
    rw [map_sub]
    abel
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
  obtain ⟨δ,hδ,Uband,hU,hWU,hFloor⟩ :=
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
  have hIQ := actualSuperquadraticReadout_on_H10 D hp γ a hγ ha
    (Q : Set X) Q.isOpen I hi Z
  have hZeroQ :
      restrictCLM Q.isOpen.measurableSet (subset_univ (Q : Set X))
        (zeroExtendWkp0 D.carrier.isOpen.measurableSet Z)=
      restrictCLM Q.isOpen.measurableSet hQD Z.val := by
    apply wkpBaseCoordinateCLM_injective Q.isOpen
    apply Lp.ext
    filter_upwards [
      restrictCLM_apply_ae Q.isOpen.measurableSet (subset_univ (Q : Set X))
        (zeroExtendWkp0 D.carrier.isOpen.measurableSet Z) (baseIndex (m+1) 1),
      (zeroExtendWkp0_coordinate_ae_on D.carrier.isOpen.measurableSet Z
        (baseIndex (m+1) 1)).filter_mono (ae_mono (domainMeasure_le hQD)),
      restrictCLM_apply_ae Q.isOpen.measurableSet hQD Z.val (baseIndex (m+1) 1)]
        with x ha hb hc
    exact ha.trans (hb.trans hc.symm)
  have hQGraph :
      restrictCLM Q.isOpen.measurableSet (subset_univ (Q : Set X)) (w.gluing (u,z))=
      restrictCLM Q.isOpen.measurableSet (subset_univ (Q : Set X)) U := by
    calc
      _ = restrictCLM Q.isOpen.measurableSet hQD L+I z := hRead
      _ = restrictCLM Q.isOpen.measurableSet hQD L+
          restrictCLM Q.isOpen.measurableSet hQD Z.val :=
        congrArg (fun v : H1SpaceOn (m+1) (Q : Set X) =>
          restrictCLM Q.isOpen.measurableSet hQD L+v) (hIQ.trans hZeroQ)
      _ = restrictCLM Q.isOpen.measurableSet hQD UD := by
        change restrictCLM Q.isOpen.measurableSet hQD L+
          restrictCLM Q.isOpen.measurableSet hQD (UD-L)=_
        rw [map_sub]
        abel
      _ = _ := by
        have hc := congrArg (fun A => A U)
          (restrictCLM_comp (k := 1) (p := (2 : ENNReal))
            Q.isOpen.measurableSet D.carrier.isOpen.measurableSet hQD
            (subset_univ (D.carrier : Set X)))
        exact hc
  refine ⟨u,z,rfl,hzField,?_⟩
  have hDScalar : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (Q : Set X),
      wkpBaseCoordinateCLM (w.gluing (u,z)) x=wkpBaseCoordinateCLM U x := by
    have hA := restrictCLM_apply_ae Q.isOpen.measurableSet (subset_univ (Q : Set X))
      (w.gluing (u,z)) (baseIndex (m+1) 1)
    have hB := restrictCLM_apply_ae Q.isOpen.measurableSet (subset_univ (Q : Set X))
      U (baseIndex (m+1) 1)
    rw [hQGraph] at hA
    filter_upwards [hA,hB] with x ha hb
    exact ha.symm.trans hb
  have hOEq : restrictCLM O.isOpen.measurableSet (subset_univ (O : Set X))
      (w.gluing (u,z))=
      restrictCLM O.isOpen.measurableSet (subset_univ (O : Set X)) U :=
    w.exterior u z
  have hOScalar : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      wkpBaseCoordinateCLM (w.gluing (u,z)) x=wkpBaseCoordinateCLM U x := by
    have hA := restrictCLM_apply_ae O.isOpen.measurableSet (subset_univ (O : Set X))
      (w.gluing (u,z)) (baseIndex (m+1) 1)
    have hB := restrictCLM_apply_ae O.isOpen.measurableSet (subset_univ (O : Set X))
      U (baseIndex (m+1) 1)
    rw [hOEq] at hA
    filter_upwards [hA,hB] with x ha hb
    exact ha.symm.trans hb
  have hd := (ae_restrict_iff' Q.isOpen.measurableSet).mp hDScalar
  have ho := (ae_restrict_iff' O.isOpen.measurableSet).mp hOScalar
  have hnf : ∀ᵐ x ∂(volume : Measure X),x∉frontier (D.carrier : Set X) :=
    compl_mem_ae_iff.mpr (volume_frontier_smoothBoundedDomain D)
  apply wkpBaseCoordinateCLM_injective w.nativeWindow.room.isOpen
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_of_ae ho,
    ae_restrict_of_ae hnf,ae_restrict_mem w.nativeWindow.room.isOpen.measurableSet,
    restrictCLM_apply_ae w.nativeWindow.room.isOpen.measurableSet
      (subset_univ (w.nativeWindow.room : Set X)) (w.gluing (u,z)) (baseIndex (m+1) 1),
    restrictCLM_apply_ae w.nativeWindow.room.isOpen.measurableSet
      (subset_univ (w.nativeWindow.room : Set X)) U (baseIndex (m+1) 1)]
      with x hd ho hn hx ha hb
  apply ha.trans
  apply Eq.trans _ hb.symm
  by_cases hxD : x∈D.carrier
  · exact hd ⟨hxD,w.nativeWindow.room_inside hx⟩
  · have hnc : x∉closure (D.carrier : Set X) := by
      intro hc
      apply hn
      rw [D.carrier.isOpen.frontier_eq]
      exact ⟨hc,hxD⟩
    have hxO : x∈(O : Set X) := by
      rw [hExterior]
      exact ⟨w.nativeWindow.inside hx,hnc⟩
    exact ho hxO

end WeightedCalderon.PhysicalExterior
