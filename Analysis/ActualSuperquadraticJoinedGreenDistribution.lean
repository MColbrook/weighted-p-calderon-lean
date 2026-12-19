module
public import ActualSuperquadraticGreenWindowFactory
public import ActualSuperquadraticGreenWindowCoherence
public import CompatibleWindowMetricGreenDistribution
public import ActualMatchedWindowJointIntegrability
/-! Genuine full metric Green distribution of the SAME actual varying compact coupled source family. Native compatible-window packaging derives joint L1 including diagonal and every product-test metric density law from actual matched windows. Codex AI; Root/Native source and distribution proofs reused with attribution. No global Q, Green, integrability, density or point-law certificate is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.ExteriorHilbert
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set Filter TopologicalSpace CalderonN
open WeightedCalderon.DistributionRegularity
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

theorem exists_actual_superquadratic_joined_green_distribution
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
      (∀ (K : Set X),IsCompact K → K⊆T →
        Nonempty (SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) ∧
        ∀ w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K,
          EqOn H w.kernel (CalderonN.OffDiagonal (w.room : Set X))) ∧
    let S : Opens X := ⟨T,hT⟩
    let D := actualMetricGreenKernelDistribution S g H
    GreenGerm T g H ∧ LocallyIntegrableOn H (T ×ˢ T) volume ∧
    Measurable H ∧ (∀ x y, H (x,y) = H (y,x)) ∧
    (∀ q, q ∉ OffDiagonal T → H q = 0) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z : X × X =>
        Ψ z * (chartVolume g z.1 * H z * chartVolume g z.2))
        ((volume.restrict T).prod (volume.restrict T)) ∧
      D Ψ = ∫ z : X × X,
        Ψ z * (chartVolume g z.1 * H z * chartVolume g z.2)
        ∂((volume.restrict T).prod (volume.restrict T))) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D Ψ = D (nativeProductTestSwap S S Ψ)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x) * chartVolume g x ∂volume.restrict T) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeProductTestSwap S S
        (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg
          (nativeProductTestSwap S S Ψ))) =
        ∫ x, Ψ (x,x) * chartVolume g x ∂volume.restrict T) ∧
    D.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : X × X => chartVolume g z.1 * H z * chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (X × X))) ⊤ := by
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
  have hCompactCover : ∀ K : Set X,IsCompact K → K⊆T →
      ∃ i : I,K⊆(W i : Set X) := by
    intro K hK hKT
    obtain ⟨w⟩ := hExist K hK hKT
    exact ⟨⟨⟨K,hK,hKT⟩,w⟩,fun x hx => w.covers (Or.inr hx)⟩
  have hGerm : ∀ i : I,CalderonN.GreenGerm (W i : Set X) g (A i) :=
    fun i => i.2.green
  have hJoint (i : I) : LocallyIntegrableOn (A i)
      ((W i : Set X)×ˢ(W i : Set X)) volume :=
    ActualMatchedKernelWindow.joint_locallyIntegrable D Dhat
      (CalderonN.divergenceCoeff i.2.model)
      (smoothMetric_divergenceCoeff_global i.2.model i.2.smoothModel)
      i.2.nativeElliptic i.2.source (i.2.sourceRoom : Set X) i.2.nativeWindow
  let H := compatibleWindowPatchedKernel T W A hCover
  have hActual := actual_compatible_window_metric_green_distribution
    T hT g hg W A hCover hInside hAgree hCompactCover hGerm hJoint
  dsimp only at hActual
  refine ⟨H,?_,hActual.2⟩
  intro K hK hKT
  refine ⟨hExist K hK hKT,?_⟩
  intro w
  exact hActual.1 ⟨⟨K,hK,hKT⟩,w⟩

end WeightedCalderon.PhysicalExterior
