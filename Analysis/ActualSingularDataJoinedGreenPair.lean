module
public import ActualSingularOriginalJoinedSourceGreenGerm
public import ActualSingularFullPhysicalSourceConclusions
public import ActualDataEnlargedExteriorReadout

/-! Direct COMMON-exterior actual-DATA construction of BOTH singular original
joined Green germs. Each full measured source factory is selected ONCE. Its
SAME G/M/L enlarged Q retains the whole critical/finite-original-energy
constrained H01 equation and all three integrabilities. Its actual source
rectangle patch supplies the Green germ through the ENTIRE original regular
component. Actual DATA compare these SAME Q exterior graphs; genuine window
readout uniqueness and patch identification give the exterior kernel equality.
The common smooth comparison metric and its literal original collar matches
are explicit geometry inputs, not a replacement of the original metric deep
inside either component. No Green, kernel, source or PDE certificate is input.
Codex AI. Attributed actual singular full-form,
DATA and matched-window constructions by Codex AI,
and earlier original-metric joining/Green patch proofs, are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.SingularSource
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩

theorem exists_actual_singular_DATA_common_exterior_original_green_pair
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hClosure : closure (D.carrier : Set X) ⊆ Dhat.carrier)
    (hExterior : (O : Set X) = (Dhat.carrier : Set X) \ closure (D.carrier : Set X))
    (hFront : frontier (O : Set X) =
      frontier (D.carrier : Set X) ∪ frontier (Dhat.carrier : Set X))
    (hp : 1 < p) (hp2 : p < 2) (hn : 3 ≤ m+1)
    (γ₁ γ₂ : X → ℝ) (a₁ a₂ : X → X)
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set X)))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set X)))
    (hne₁ : ∀ x ∈ frontier (D.carrier : Set X), a₁ x ≠ 0)
    (hne₂ : ∀ x ∈ frontier (D.carrier : Set X), a₂ x ≠ 0)
    (hDATA : actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ =
      actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (F₁ F₂ : X → ℝ) (hF₁ : ContDiff ℝ 1 F₁) (hF₂ : ContDiff ℝ 1 F₂)
    (hu₁ : IsWeakSolution D.carrier p γ₁ F₁ (gradient F₁))
    (hu₂ : IsWeakSolution D.carrier p γ₂ F₂ (gradient F₂))
    (hRelative₁ : ContDiffOn ℝ ∞ F₁
      (closure (D.carrier : Set X) ∩ {x | gradient F₁ x ≠ 0}))
    (hRelative₂ : ContDiffOn ℝ ∞ F₂
      (closure (D.carrier : Set X) ∩ {x | gradient F₂ x ≠ 0}))
    (hField₁ : EqOn a₁ (gradient F₁) (closure (D.carrier : Set X)))
    (hField₂ : EqOn a₂ (gradient F₂) (closure (D.carrier : Set X)))
    (seed₁ seed₂ : X) (hSeed₁ : seed₁ ∈ D.carrier) (hSeed₂ : seed₂ ∈ D.carrier)
    (hNonSeed₁ : gradient F₁ seed₁ ≠ 0) (hNonSeed₂ : gradient F₂ seed₂ ≠ 0)
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (U₁ U₂ : Set X) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hΓU₁ : frontier (D.carrier : Set X) ⊆ U₁)
    (hΓU₂ : frontier (D.carrier : Set X) ⊆ U₂)
    (hCD₁ : ∀ x ∈ (D.carrier : Set X) ∩ U₁, ∀ i j,
      divergenceCoeff g x i j = LinearizedLocal.coefficient p γ₁ a₁ i j x)
    (hCD₂ : ∀ x ∈ (D.carrier : Set X) ∩ U₂, ∀ i j,
      divergenceCoeff g x i j = LinearizedLocal.coefficient p γ₂ a₂ i j x)
    (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive
      (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hBSym : AESymmetricCoefficient bE)
    (hCO₁ : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x ∈ U₁ → bE i j x = divergenceCoeff g x i j)
    (hCO₂ : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x ∈ U₂ → bE i j x = divergenceCoeff g x i j) :
    let C₁ := connectedComponentIn ((D.carrier : Set X) ∩ {x | gradient F₁ x ≠ 0}) seed₁
    let C₂ := connectedComponentIn ((D.carrier : Set X) ∩ {x | gradient F₂ x ≠ 0}) seed₂
    let S := frontier (Dhat.carrier : Set X)
    let M₁ := actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
    let M₂ := actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
    let L₁ := actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ O S
    let L₂ := actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ O S
    let hΓhatO : frontier (Dhat.carrier : Set X) ⊆ frontier (O : Set X) := by
      rw [hFront]; exact subset_union_right
    let hODhat : (O : Set X) ⊆ Dhat.carrier := by
      rw [hExterior]; exact sdiff_subset
    ∃ (G₁ : partialDirichletH1 O S × M₁.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set X))
      (he₁ : ∀ u z, restrictCLM O.isOpen.measurableSet (subset_univ (O : Set X))
        (G₁ (u,z)) = u.val)
      (G₂ : partialDirichletH1 O S × M₂.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set X))
      (he₂ : ∀ u z, restrictCLM O.isOpen.measurableSet (subset_univ (O : Set X))
        (G₂ (u,z)) = u.val),
    let Q₁ := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M₁.toSubmodule L₁ G₁ he₁
    let Q₂ := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M₂.toSubmodule L₂ G₂ he₂
    ActualSingularFullPhysicalSourceConclusions D Dhat O p γ₁ a₁ bE Q₁ ∧
    ActualSingularFullPhysicalSourceConclusions D Dhat O p γ₂ a₂ bE Q₂ ∧
    (∀ (J : Set X) (hJ : MeasurableSet J), J ⊆ O →
      ∀ F : DerivLp (m+1) 2 J,
        restrictCLM O.isOpen.measurableSet hODhat
          (Q₁ (sourceExtension (Dhat.carrier : Set X) J hJ F)).val =
        restrictCLM O.isOpen.measurableSet hODhat
          (Q₂ (sourceExtension (Dhat.carrier : Set X) J hJ F)).val) ∧
    ∃ (R₁ R₂ : Set X)
      (cover₁ : ∀ q ∈ SuperquadraticSource.regularOffDiagonal R₁,
        ∃ r : ActualSourceKernelRectangle Dhat Q₁ R₁, q.1 ∈ r.V ∧ q.2 ∈ r.U)
      (cover₂ : ∀ q ∈ SuperquadraticSource.regularOffDiagonal R₂,
        ∃ r : ActualSourceKernelRectangle Dhat Q₂ R₂, q.1 ∈ r.V ∧ q.2 ∈ r.U),
      let H₁ := actualPatchedSourceKernel Dhat Q₁ R₁ cover₁
      let H₂ := actualPatchedSourceKernel Dhat Q₂ R₂ cover₂
      Measurable H₁ ∧ Measurable H₂ ∧
      (∀ x y, H₁ (x,y) = H₁ (y,x)) ∧ (∀ x y, H₂ (x,y) = H₂ (y,x)) ∧
      ∃ (T₁ T₂ N : Opens X) (gT₁ gT₂ : MetricField (m+1)),
        frontier (D.carrier : Set X) ⊆ N ∧ N ≤ T₁ ∧ N ≤ T₂ ∧
        C₁ ⊆ T₁ ∧ C₂ ⊆ T₂ ∧ T₁ ≤ Dhat.carrier ∧ T₂ ≤ Dhat.carrier ∧
        SmoothMetric (T₁ : Set X) gT₁ ∧ SmoothMetric (T₂ : Set X) gT₂ ∧
        EqOn gT₁ (linearizedMetric p γ₁ (gradient F₁)) C₁ ∧
        EqOn gT₂ (linearizedMetric p γ₂ (gradient F₂)) C₂ ∧
        EqOn gT₁ g (N : Set X) ∧ EqOn gT₂ g (N : Set X) ∧
        GreenGerm (T₁ : Set X) gT₁ H₁ ∧ GreenGerm (T₂ : Set X) gT₂ H₂ ∧
        EqOn H₁ H₂ (OffDiagonal ((O : Set X) ∩ (T₁ : Set X) ∩ (T₂ : Set X))) := by
  dsimp only
  let S := frontier (Dhat.carrier : Set X)
  let M₁ := actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
  let M₂ := actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
  let L₁ := actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ O S
  let L₂ := actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ O S
  have hΓhatO : frontier (Dhat.carrier : Set X) ⊆ frontier (O : Set X) := by
    rw [hFront]; exact subset_union_right
  have hODhat : (O : Set X) ⊆ Dhat.carrier := by rw [hExterior]; exact sdiff_subset
  obtain ⟨G₁,he₁,hAll₁⟩ :=
    exists_actual_singular_full_measured_collar_metric_green_distribution
      g hg D Dhat O hClosure hExterior hFront hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ U₁ hU₁ hΓU₁ hCD₁
  obtain ⟨G₂,he₂,hAll₂⟩ :=
    exists_actual_singular_full_measured_collar_metric_green_distribution
      g hg D Dhat O hClosure hExterior hFront hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ U₂ hU₂ hΓU₂ hCD₂
  obtain ⟨hCritical₁,hFull₁,δ₁,W₁,hW₁,hδ₁,hΓW₁,hWU₁,α₁,hA₁,
      hSymR₁,hHom₁,hExt₁,hM₁,hMM₁,hOld₁⟩ := hAll₁ bE hB hBSym hCO₁
  obtain ⟨hCritical₂,hFull₂,δ₂,W₂,hW₂,hδ₂,hΓW₂,hWU₂,α₂,hA₂,
      hSymR₂,hHom₂,hExt₂,hM₂,hMM₂,hOld₂⟩ := hAll₂ bE hB hBSym hCO₂
  let Q₁ := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M₁.toSubmodule L₁ G₁ he₁
  let Q₂ := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M₂.toSubmodule L₂ G₂ he₂
  have hSym₁ : ∀ F H, ⟪baseCoordCLM (Q₁ F),H⟫_ℝ = ⟪F,baseCoordCLM (Q₁ H)⟫_ℝ :=
    exteriorEnlargedH10Source_selfadjoint Dhat O hΓhatO bE hB M₁.toSubmodule
      L₁ G₁ he₁ (exteriorMatrixForm_symmetric O S bE hBSym)
  have hSym₂ : ∀ F H, ⟪baseCoordCLM (Q₂ F),H⟫_ℝ = ⟪F,baseCoordCLM (Q₂ H)⟫_ℝ :=
    exteriorEnlargedH10Source_selfadjoint Dhat O hΓhatO bE hB M₂.toSubmodule
      L₂ G₂ he₂ (exteriorMatrixForm_symmetric O S bE hBSym)
  obtain ⟨w₁⟩ := exists_actual_matched_kernel_window_of_green
    D Dhat (divergenceCoeff g) (smoothMetric_divergenceCoeff_global g hg) hA₁ Q₁ W₁ hM₁
  obtain ⟨w₂⟩ := exists_actual_matched_kernel_window_of_green
    D Dhat (divergenceCoeff g) (smoothMetric_divergenceCoeff_global g hg) hA₂ Q₂ W₂ hM₂
  have hBoundary₁ : ∀ x ∈ frontier (D.carrier : Set X), gradient F₁ x ≠ 0 := by
    intro x hx
    rw [←hField₁ (frontier_subset_closure hx)]
    exact hne₁ x hx
  have hBoundary₂ : ∀ x ∈ frontier (D.carrier : Set X), gradient F₂ x ≠ 0 := by
    intro x hx
    rw [←hField₂ (frontier_subset_closure hx)]
    exact hne₂ x hx
  have hGlobal₁ := fun F Φ hCrit hEnergy => (hFull₁ F Φ hCrit hEnergy).2.2.2
  have hGlobal₂ := fun F Φ hCrit hEnergy => (hFull₂ F Φ hCrit hEnergy).2.2.2
  have hInterior₁ : ∀ x ∈ (D.carrier : Set X) ∩ w₁.room, ∀ i j,
      divergenceCoeff g x i j = LinearizedLocal.coefficient p γ₁ a₁ i j x :=
    fun x hx => hCD₁ x ⟨hx.1,(hWU₁ (w₁.room_inside hx.2)).1⟩
  have hInterior₂ : ∀ x ∈ (D.carrier : Set X) ∩ w₂.room, ∀ i j,
      divergenceCoeff g x i j = LinearizedLocal.coefficient p γ₂ a₂ i j x :=
    fun x hx => hCD₂ x ⟨hx.1,(hWU₂ (w₂.room_inside hx.2)).1⟩
  have hExteriorCoeff₁ : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x ∈ w₁.room → divergenceCoeff g x i j = bE i j x :=
    fun i j => (hCO₁ i j).mono (fun x hx hxw =>
      (hx (hWU₁ (w₁.room_inside hxw)).1).symm)
  have hExteriorCoeff₂ : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x ∈ w₂.room → divergenceCoeff g x i j = bE i j x :=
    fun i j => (hCO₂ i j).mono (fun x hx hxw =>
      (hx (hWU₂ (w₂.room_inside hxw)).1).symm)
  obtain ⟨R₁,gT₁,hR₁,hΓR₁,hC₁R₁,hR₁D,hgT₁,hOriginal₁,hCollar₁,
      cover₁,hGreen₁,hMeas₁,hSymH₁,hZero₁,hEq₁⟩ :=
    exists_actual_singular_original_joined_source_greenGerm
      D Dhat O hClosure hExterior hp hp2 γ₁ a₁ hγ₁ ha₁ bE Q₁ hGlobal₁
      hn F₁ hF₁ hu₁ hRelative₁ hField₁ hBoundary₁ seed₁ hSeed₁ hNonSeed₁
      g hg hA₁ W₁ w₁ hInterior₁ hExteriorCoeff₁ hSym₁
  obtain ⟨R₂,gT₂,hR₂,hΓR₂,hC₂R₂,hR₂D,hgT₂,hOriginal₂,hCollar₂,
      cover₂,hGreen₂,hMeas₂,hSymH₂,hZero₂,hEq₂⟩ :=
    exists_actual_singular_original_joined_source_greenGerm
      D Dhat O hClosure hExterior hp hp2 γ₂ a₂ hγ₂ ha₂ bE Q₂ hGlobal₂
      hn F₂ hF₂ hu₂ hRelative₂ hField₂ hBoundary₂ seed₂ hSeed₂ hNonSeed₂
      g hg hA₂ W₂ w₂ hInterior₂ hExteriorCoeff₂ hSym₂
  let H₁ := actualPatchedSourceKernel Dhat Q₁ R₁ cover₁
  let H₂ := actualPatchedSourceKernel Dhat Q₂ R₂ cover₂
  let T₁ : Opens X := ⟨R₁ ∩ ((w₁.room : Set X) ∪ D.carrier),
    hR₁.inter (w₁.room.isOpen.union D.carrier.isOpen)⟩
  let T₂ : Opens X := ⟨R₂ ∩ ((w₂.room : Set X) ∪ D.carrier),
    hR₂.inter (w₂.room.isOpen.union D.carrier.isOpen)⟩
  let N : Opens X := ⟨(T₁ : Set X) ∩ T₂ ∩ w₁.room ∩ w₂.room,
    ((T₁.isOpen.inter T₂.isOpen).inter w₁.room.isOpen).inter w₂.room.isOpen⟩
  have hΓT₁ : frontier (D.carrier : Set X) ⊆ T₁ :=
    fun x hx => ⟨hΓR₁ hx,Or.inl (w₁.frontier_inside hx)⟩
  have hΓT₂ : frontier (D.carrier : Set X) ⊆ T₂ :=
    fun x hx => ⟨hΓR₂ hx,Or.inl (w₂.frontier_inside hx)⟩
  have hΓN : frontier (D.carrier : Set X) ⊆ N :=
    fun x hx => ⟨⟨⟨hΓT₁ hx,hΓT₂ hx⟩,w₁.frontier_inside hx⟩,w₂.frontier_inside hx⟩
  have hN₁ : N ≤ T₁ := fun _ hx => hx.1.1.1
  have hN₂ : N ≤ T₂ := fun _ hx => hx.1.1.2
  have hG₁ : GreenGerm (T₁ : Set X) gT₁ H₁ :=
    GreenGerm.restrict_congr_metric hR₁ T₁.isOpen inter_subset_left hgT₁
      (fun _ _ => rfl) hGreen₁
  have hG₂ : GreenGerm (T₂ : Set X) gT₂ H₂ :=
    GreenGerm.restrict_congr_metric hR₂ T₂.isOpen inter_subset_left hgT₂
      (fun _ _ => rfl) hGreen₂
  have hGraph := actual_singular_data_enlarged_source_exterior_eq
    D Dhat hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hDATA
    O hExterior hFront bE hB G₁ G₂ he₁ he₂
  refine ⟨G₁,he₁,G₂,he₂,⟨hCritical₁,hFull₁⟩,⟨hCritical₂,hFull₂⟩,hGraph,
    R₁,R₂,cover₁,cover₂,hMeas₁,hMeas₂,hSymH₁,hSymH₂,
    T₁,T₂,N,gT₁,gT₂,hΓN,hN₁,hN₂,?_,?_,
    inter_subset_left.trans hR₁D,inter_subset_left.trans hR₂D,
    ⟨fun i j => (hgT₁.1 i j).mono inter_subset_left,
      fun x hx => hgT₁.2 x hx.1⟩,
    ⟨fun i j => (hgT₂.1 i j).mono inter_subset_left,
      fun x hx => hgT₂.2 x hx.1⟩,
    hOriginal₁,hOriginal₂,(fun x hx => hCollar₁ hx.1.2),
    (fun x hx => hCollar₂ hx.2),hG₁,hG₂,?_⟩
  · intro x hx
    exact ⟨hC₁R₁ hx,Or.inr ((connectedComponentIn_subset _ seed₁ hx).1)⟩
  · intro x hx
    exact ⟨hC₂R₂ hx,Or.inr ((connectedComponentIn_subset _ seed₂ hx).1)⟩
  · let V : Opens X := ⟨(O : Set X) ∩ T₁ ∩ T₂,
      (O.isOpen.inter T₁.isOpen).inter T₂.isOpen⟩
    have hV₁ : V ≤ w₁.room := by
      intro x hx
      rcases hx.1.2.2 with hxw | hxD
      · exact hxw
      · have hxExt : x ∉ closure (D.carrier : Set X) := by
          exact (show x ∈ (Dhat.carrier : Set X) \ closure (D.carrier : Set X)
            from hExterior ▸ hx.1.1).2
        exact False.elim (hxExt (subset_closure hxD))
    have hV₂ : V ≤ w₂.room := by
      intro x hx
      rcases hx.2.2 with hxw | hxD
      · exact hxw
      · have hxExt : x ∉ closure (D.carrier : Set X) := by
          exact (show x ∈ (Dhat.carrier : Set X) \ closure (D.carrier : Set X)
            from hExterior ▸ hx.1.1).2
        exact False.elim (hxExt (subset_closure hxD))
    have hVO : V ≤ O := fun _ hx => hx.1.1
    have hWin := ActualMatchedKernelWindow.agree_exterior
      D Dhat (divergenceCoeff g) (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg)
      (smoothMetric_divergenceCoeff_global g hg) hA₁ hA₂ Q₁ Q₂ W₁ W₂ w₁ w₂
      O V hODhat hV₁ hV₂ hVO
      (fun F => hGraph (V : Set X) V.isOpen.measurableSet hVO F)
    intro q hq
    have h₁ : H₁ q = actualMatchedKernelFunction Dhat (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) hA₁ w₁.residual q :=
      hEq₁ ⟨⟨hq.1.1.2.1,hV₁ hq.1⟩,⟨hq.2.1.1.2.1,hV₁ hq.2.1⟩,hq.2.2⟩
    have h₂ : H₂ q = actualMatchedKernelFunction Dhat (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) hA₂ w₂.residual q :=
      hEq₂ ⟨⟨hq.1.2.1,hV₂ hq.1⟩,⟨hq.2.1.2.1,hV₂ hq.2.1⟩,hq.2.2⟩
    exact h₁.trans ((hWin hq).trans h₂.symm)

end WeightedCalderon.PhysicalExterior
