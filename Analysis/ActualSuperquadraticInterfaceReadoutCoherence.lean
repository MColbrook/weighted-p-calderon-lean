module
public import ActualSuperquadraticCompactAccessibleReadout
public import PhysicalInterfaceGraphCoherence
public import PhysicalRegularInteriorReadout
/-! Actual shared completed observations derive coherence of compact couplings.
A genuine bounded J is CONSTRUCTED on the interior of an overlap from compact
accessible-envelope geometry. The two proved plateau reading laws then give
whole H1 graph equality across both true physical sides. No shared representative
or final graph/source equality is assumed. Codex AI;
actual compact accessible readout, dense on-test restriction and smooth-boundary
null-frontier graph recovery reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.Accessibility
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "X" => Space (m+1)
local notation "b" => actualContinuousSourceBounds D p γ a hγ ha
local notation "M" => actualSuperquadraticInteriorSpace D hp γ a hγ ha
local notation "e" => testEmbedding D (b).upper hp (b).upper_nonneg γ a
  (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp

theorem exists_actual_superquadratic_shared_H1_observation
    (W : Opens X) (hWc : IsCompact (closure (W : Set X)))
    (hWA : closure (W : Set X)⊆exteriorAccessible D.carrier a) :
    ∃ J : (M).toSubmodule→L[ℝ] HkSpaceOn (m+1) 1 ((D.carrier : Set X)∩(W : Set X)),
      ∀ φ : SmoothTest D.carrier,
        J (e φ)=testRestriction D ((D.carrier : Set X)∩(W : Set X))
          (D.carrier.isOpen.inter W.isOpen) φ := by
  obtain ⟨δ,V,hV,I,_hδ,hCV,_hVU,_hVc,_hVA,_hFloor,hi,_hB,_hField,_hCoherence⟩ :=
    exists_actual_superquadratic_compact_accessible_H1_representative
      D hp γ a hγ ha (closure (W : Set X)) hWc hWA univ isOpen_univ (subset_univ _)
  have hQV : (D.carrier : Set X)∩(W : Set X)⊆V :=
    fun x hx => hCV (subset_closure hx.2)
  let J := (restrictCLM (D.carrier.isOpen.inter W.isOpen).measurableSet hQV).comp I
  refine ⟨J,?_⟩
  intro φ
  change restrictCLM (D.carrier.isOpen.inter W.isOpen).measurableSet hQV
      (I (e φ))=_
  rw [hi,testRestriction_restrict D V ((D.carrier : Set X)∩(W : Set X))
    hV (D.carrier.isOpen.inter W.isOpen) hQV]

theorem actual_superquadratic_glued_interface_graph_coherence
    (Dhat : SmoothBoundedDomain (m+1)) (O W1 W2 : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (hWc : IsCompact (closure (W1 : Set X)))
    (hWA : closure (W1 : Set X)⊆exteriorAccessible D.carrier a)
    (hWhat : (W1 : Set X)∩(W2 : Set X)⊆Dhat.carrier)
    (S : Set X)
    (G1 G2 : (partialDirichletH1 O S×(M).toSubmodule)→L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set X))
    (hG1 : ∀ u z,restrictCLM O.isOpen.measurableSet (subset_univ (O : Set X))
      (G1 (u,z))=u.val)
    (hG2 : ∀ u z,restrictCLM O.isOpen.measurableSet (subset_univ (O : Set X))
      (G2 (u,z))=u.val)
    (hRead1 : ∀ (Q : Opens X) (hQD : (Q : Set X)⊆D.carrier)
      (hQW : (Q : Set X)⊆W1)
      (J : (M).toSubmodule→L[ℝ] HkSpaceOn (m+1) 1 (Q : Set X)),
      (∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D (Q : Set X) Q.isOpen φ) →
      ∀ u z,restrictCLM Q.isOpen.measurableSet (subset_univ (Q : Set X)) (G1 (u,z))=
        physicalRegularInteriorPairReadout D O Q S hQD (M).toSubmodule J (u,z))
    (hRead2 : ∀ (Q : Opens X) (hQD : (Q : Set X)⊆D.carrier)
      (hQW : (Q : Set X)⊆W2)
      (J : (M).toSubmodule→L[ℝ] HkSpaceOn (m+1) 1 (Q : Set X)),
      (∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D (Q : Set X) Q.isOpen φ) →
      ∀ u z,restrictCLM Q.isOpen.measurableSet (subset_univ (Q : Set X)) (G2 (u,z))=
        physicalRegularInteriorPairReadout D O Q S hQD (M).toSubmodule J (u,z)) :
    ∀ u z,
      restrictCLM (W1.isOpen.inter W2.isOpen).measurableSet
        (subset_univ ((W1 : Set X)∩(W2 : Set X))) (G1 (u,z))=
      restrictCLM (W1.isOpen.inter W2.isOpen).measurableSet
        (subset_univ ((W1 : Set X)∩(W2 : Set X))) (G2 (u,z)) := by
  let W : Opens X := ⟨(W1 : Set X)∩(W2 : Set X),W1.isOpen.inter W2.isOpen⟩
  let Q : Opens X := ⟨(D.carrier : Set X)∩(W : Set X),D.carrier.isOpen.inter W.isOpen⟩
  have hClW : closure (W : Set X)⊆closure (W1 : Set X) :=
    closure_mono inter_subset_left
  have hWc' : IsCompact (closure (W : Set X)) :=
    hWc.of_isClosed_subset isClosed_closure hClW
  obtain ⟨J,hj⟩ := exists_actual_superquadratic_shared_H1_observation
    D hp γ a hγ ha W hWc' (hClW.trans hWA)
  intro u z
  apply physicalInterfaceGraphCoherence D Dhat O W hExterior hWhat (G1 (u,z)) (G2 (u,z))
  · exact (hRead1 Q inter_subset_left (fun x hx => hx.2.1) J hj u z).trans
      (hRead2 Q inter_subset_left (fun x hx => hx.2.2) J hj u z).symm
  · rw [hG1,hG2]

end WeightedCalderon.PhysicalExterior
