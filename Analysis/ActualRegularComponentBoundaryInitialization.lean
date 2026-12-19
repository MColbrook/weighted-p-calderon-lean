module
public import ActualRegularComponentScalarCompletion
public import BoundaryJoinedRegular
public import GlobalSmoothBackgroundContinuation
/-! A true local original boundary patch CONSTRUCTS its interior regular
component, its boundary contact and a compact source cap with nonempty open
interior. The same scalar/gradient is used throughout; no component,
boundary-joined membership or source-cap certificate is an input.
Codex AI; attributed actual gradient continuity, genuine component
topology, open boundary contact and compact Euclidean ball geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open WeightedCalderon.Accessibility
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem exists_actual_boundary_regular_component_and_source_cap
    (D : SmoothBoundedDomain (m+1)) (F : X → ℝ) (hF : ContDiff ℝ 1 F)
    (Γ W : Set X) (hW : IsOpen W)
    (hConn : IsConnected (W∩(D.carrier : Set X)))
    (hNonW : ∀ x∈W,gradient F x≠0)
    (P : X) (hP : P∈frontier (D.carrier : Set X))
    (hPΓ : P∈Γ) (hPW : P∈W) :
    ∃ seed : X,seed∈W∩(D.carrier : Set X) ∧
      let C := connectedComponentIn ((D.carrier : Set X)∩{x | gradient F x≠0}) seed
      IsOpen C ∧ IsConnected C ∧ seed∈C ∧
        C⊆(D.carrier : Set X)∩{x | gradient F x≠0} ∧
        W∩(D.carrier : Set X)⊆C ∧ P∈closure C ∧
        C⊆boundaryJoinedRegular D.carrier (gradient F) Γ ∧
        ∃ (Kcap : Compacts X) (V : Set X),
          (Kcap : Set X)⊆W∩(D.carrier : Set X) ∧
          IsOpen V ∧ V.Nonempty ∧ seed∈V ∧ V⊆(Kcap : Set X) := by
  obtain ⟨seed,hSeedW⟩ := hConn.1
  let S := (D.carrier : Set X)∩{x | gradient F x≠0}
  let C := connectedComponentIn S seed
  have hS : IsOpen S :=
    D.carrier.isOpen.inter
      (isClosed_eq (actual_gradient_continuous_of_C1 F hF)
        continuous_const).isOpen_compl
  have hSeedS : seed∈S := ⟨hSeedW.2,hNonW seed hSeedW.1⟩
  have hC : IsOpen C := hS.connectedComponentIn
  have hCConn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hSeedS
  have hSeedC : seed∈C := mem_connectedComponentIn hSeedS
  have hCS : C⊆S := connectedComponentIn_subset S seed
  have hWC : W∩(D.carrier : Set X)⊆C :=
    hConn.2.subset_connectedComponentIn hSeedW
      (fun x hx => ⟨hx.2,hNonW x hx.1⟩)
  have hPClosure : P∈closure (W∩(D.carrier : Set X)) := by
    rw [inter_comm]
    exact sourceContact_mem_closure_inter (frontier_subset_closure hP)
      (hW.mem_nhds hPW)
  have hPC : P∈closure C := (closure_mono hWC) hPClosure
  have hJoined : C⊆boundaryJoinedRegular D.carrier (gradient F) Γ :=
    fun x hx => ⟨seed,hx,P,hPΓ,hPC⟩
  refine ⟨seed,hSeedW,?_⟩
  dsimp only
  refine ⟨hC,hCConn,hSeedC,hCS,hWC,hPC,hJoined,?_⟩
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp (hW.inter D.carrier.isOpen) seed hSeedW
  let Kcap : Compacts X := ⟨closedBall seed (r/2),isCompact_closedBall _ _⟩
  let V : Set X := ball seed (r/4)
  have hSmall : 0<r/4 := by linarith
  refine ⟨Kcap,V,?_,isOpen_ball,⟨seed,mem_ball_self hSmall⟩,
    mem_ball_self hSmall,?_⟩
  · intro x hx
    apply hBall
    change dist x seed<r
    have hd : dist x seed≤r/2 := hx
    linarith
  · intro x hx
    change dist x seed≤r/2
    have hd : dist x seed<r/4 := hx
    linarith

end WeightedCalderon.GreenSource
