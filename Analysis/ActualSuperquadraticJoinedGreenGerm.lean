module
public import ActualSuperquadraticGreenWindowFactory
public import ActualSuperquadraticGreenWindowCoherence
public import CompatibleWindowKernelPatch
/-! Construct actual compact Green-window data from the original coupled source hypotheses. Every field is a proved output of the compact source/model/native Green factory, not a caller inverse or geometry certificate. Codex AI; attributed genuine source/Green construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.ExteriorHilbert
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff Distributions
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

theorem exists_actual_superquadratic_joined_greenGerm
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hn : 3 ≤ m+1)
    (hClosure : closure (D.carrier : Set X)⊆Dhat.carrier)
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (hFront : frontier (O : Set X)=frontier (D.carrier : Set X)∪frontier (Dhat.carrier : Set X))
    (hp : 2<p) (γ : X→ℝ) (a : X→X)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (hne : ∀ x∈frontier (D.carrier : Set X),a x≠0)
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hBsym : ∀ u v : partialDirichletH1 O (frontier (Dhat.carrier : Set X)),
      exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE u v=
        exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE v u)
    (T : Set X) (hT : IsOpen T) (hTD : T⊆Dhat.carrier)
    (hTA : T⊆exteriorAccessible D.carrier a)
    (hΓT : frontier (D.carrier : Set X)⊆T)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric T g)
    (hMatchD : ∀ x∈(D.carrier : Set X)∩T,∀ i j,
      CalderonN.divergenceCoeff g x i j=LinearizedLocal.coefficient p γ a i j x)
    (hMatchO : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x∈T → CalderonN.divergenceCoeff g x i j=bE i j x)
 :
    let hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X) := by
      rw [hFront]
      exact subset_union_right
    ∃ H : X×X→ℝ,
      CalderonN.GreenGerm T g H ∧ Measurable H ∧
      (∀ x y,H (x,y)=H (y,x)) ∧
      (∀ q,q∉CalderonN.OffDiagonal T → H q=0) ∧
      ∀ (K : Set X),IsCompact K → K⊆T →
        Nonempty (SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) ∧
        ∀ w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K,
          EqOn H w.kernel (CalderonN.OffDiagonal (w.room : Set X)) := by
  classical
  dsimp only
  let hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X) := by
    rw [hFront]
    exact subset_union_right
  have hExist (K : Set X) (hK : IsCompact K) (hKT : K⊆T) :
      Nonempty (SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) :=
    exists_actual_superquadratic_green_window_data
      D Dhat O hn hClosure hExterior hFront hp γ a hγ ha hne bE hB hBsym
        T hT hTD hTA hΓT g hg hMatchD hMatchO K hK hKT
  let I := Σ k : {K : Set X // IsCompact K ∧ K⊆T},
    SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g k.val
  let W : I→Opens X := fun i => i.2.room
  let A : I→X×X→ℝ := fun i => i.2.kernel
  have hCover : ∀ q∈CalderonN.OffDiagonal T,∃ i : I,q.1∈W i ∧ q.2∈W i := by
    intro q hq
    let K : Set X := {q.1,q.2}
    have hK : IsCompact K :=
      (isCompact_singleton : IsCompact ({q.2} : Set X)).insert q.1
    have hKT : K⊆T := by
      intro x hx
      change x=q.1 ∨ x=q.2 at hx
      rcases hx with rfl | rfl
      · exact hq.1
      · exact hq.2.1
    obtain ⟨w⟩ := hExist K hK hKT
    let i : I := ⟨⟨K,hK,hKT⟩,w⟩
    refine ⟨i,?_,?_⟩
    · exact w.covers (Or.inr (by simp [K]))
    · exact w.covers (Or.inr (by simp [K]))
  have hInside : ∀ i : I,(W i : Set X)⊆T :=
    fun i => i.2.room_inside
  have hAgree : ∀ i j : I,EqOn (A i) (A j)
      (CalderonN.OffDiagonal ((W i : Set X)∩(W j : Set X))) :=
    fun i j => SuperquadraticCompactGreenWindow.kernel_agree_on_overlap hExterior i.2 j.2
  have hSmooth : ∀ i : I,ContDiffOn ℝ ∞ (A i)
      (CalderonN.OffDiagonal (W i : Set X)) :=
    fun i => i.2.kernel_smooth
  have hSym : ∀ i : I,∀ q∈CalderonN.OffDiagonal (W i : Set X),
      A i q=A i (q.2,q.1) :=
    fun i => i.2.kernel_symmetric
  obtain ⟨H,hEq,hHs,hHm,hHsym,hH0⟩ :=
    exists_actual_compatible_window_kernel_patch T W A hCover hInside hAgree hSmooth hSym hT
  have hGreen : CalderonN.GreenGerm T g H := by
    apply actual_greenGerm_of_compact_local_germs T hT g hg H hHs
      (fun q _hq => hHsym q.1 q.2)
    intro K hK hKT
    obtain ⟨w⟩ := hExist K hK hKT
    let i : I := ⟨⟨K,hK,hKT⟩,w⟩
    exact ⟨w.room,w.kernel,(fun x hx => w.covers (Or.inr hx)),
      w.room_inside,w.green,hEq i⟩
  refine ⟨H,hGreen,hHm,hHsym,hH0,?_⟩
  intro K hK hKT
  refine ⟨hExist K hK hKT,?_⟩
  intro w
  exact hEq ⟨⟨K,hK,hKT⟩,w⟩

end WeightedCalderon.PhysicalExterior
