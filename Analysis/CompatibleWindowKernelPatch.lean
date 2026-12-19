module
public import CompactLocalGreenGermAssembly
public import PatchedInverseKernel

/-! Patch ANY compatible family of true open-window kernels. The family
may arise from varying coherent source operators Q_K: NO global operator,
source covariance, Green certificate or fixed comparison tensor occurs
in this choice/smoothness theorem. Two-point cover and actual pairwise
overlap equality identify the chosen kernel with EVERY local window.
Codex AI; actual choice/germ/measurability proof
pattern reused with attribution from Physical's actual rectangle patches. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal_isOpen)
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {I : Type*}
variable (T : Set (Space (m+1))) (W : I→Opens (Space (m+1))) (K : I→(Space (m+1))×(Space (m+1))→ℝ)
variable (cover : ∀ q∈OffDiagonal T,∃ i,q.1∈W i ∧ q.2∈W i)

def compatibleWindowPatchedKernel
    (T : Set (Space (m+1))) (W : I→Opens (Space (m+1)))
    (K : I→(Space (m+1))×(Space (m+1))→ℝ)
    (cover : ∀ q∈OffDiagonal T,∃ i,q.1∈W i ∧ q.2∈W i)
    (q : (Space (m+1))×(Space (m+1))) : ℝ := by
  classical
  exact if hq : q∈OffDiagonal T then K (cover q hq).choose q else 0

variable (hInside : ∀ i,(W i : Set (Space (m+1)))⊆T)
variable (hAgree : ∀ i j,EqOn (K i) (K j)
  (OffDiagonal ((W i : Set (Space (m+1)))∩(W j : Set (Space (m+1))))))
variable (hSmooth : ∀ i,ContDiffOn ℝ ∞ (K i) (OffDiagonal (W i : Set (Space (m+1)))))
variable (hSym : ∀ i,∀ q∈OffDiagonal (W i : Set (Space (m+1))),K i q=K i (q.2,q.1))
local notation "G" => compatibleWindowPatchedKernel T W K cover

include hInside hAgree in
theorem compatibleWindowPatchedKernel_eq_on_window (i : I) :
    EqOn G (K i) (OffDiagonal (W i : Set (Space (m+1)))) := by
  intro q hq
  have hqT : q∈OffDiagonal T := ⟨hInside i hq.1,hInside i hq.2.1,hq.2.2⟩
  have hs := (cover q hqT).choose_spec
  unfold compatibleWindowPatchedKernel
  rw [dite_eq_left hqT]
  exact hAgree (cover q hqT).choose i ⟨⟨hs.1,hq.1⟩,⟨hs.2,hq.2.1⟩,hq.2.2⟩

include hInside hAgree hSmooth in
theorem compatibleWindowPatchedKernel_contDiffOn :
    ContDiffOn ℝ ∞ G (OffDiagonal T) := by
  intro q hq
  let i := (cover q hq).choose
  have hs := (cover q hq).choose_spec
  have hqW : q∈OffDiagonal (W i : Set (Space (m+1))) := ⟨hs.1,hs.2,hq.2.2⟩
  have hN : OffDiagonal (W i : Set (Space (m+1)))∈𝓝 q :=
    (regularOffDiagonal_isOpen (W i : Set (Space (m+1))) (W i).isOpen).mem_nhds hqW
  have he : G =ᶠ[𝓝 q] K i := eventually_of_mem hN
    (compatibleWindowPatchedKernel_eq_on_window T W K cover hInside hAgree i)
  exact ((hSmooth i).contDiffAt hN).congr_of_eventuallyEq he |>.contDiffWithinAt

theorem compatibleWindowPatchedKernel_zero_outside
    (q : (Space (m+1))×(Space (m+1))) (hq : q∉OffDiagonal T) : G q=0 := by
  unfold compatibleWindowPatchedKernel
  rw [dite_eq_right hq]

include hInside hAgree hSym in
theorem compatibleWindowPatchedKernel_symmetric (x y : (Space (m+1))) :
    G (x,y)=G (y,x) := by
  by_cases hq : (x,y)∈OffDiagonal T
  · let i := (cover (x,y) hq).choose
    have hs := (cover (x,y) hq).choose_spec
    have hleft : G (x,y)=K i (x,y) := compatibleWindowPatchedKernel_eq_on_window
      T W K cover hInside hAgree i ⟨hs.1,hs.2,hq.2.2⟩
    have hright : G (y,x)=K i (y,x) := compatibleWindowPatchedKernel_eq_on_window
      T W K cover hInside hAgree i ⟨hs.2,hs.1,hq.2.2.symm⟩
    exact hleft.trans ((hSym i (x,y) ⟨hs.1,hs.2,hq.2.2⟩).trans hright.symm)
  · have hflip : (y,x)∉OffDiagonal T :=
      fun h => hq ⟨h.2.1,h.1,h.2.2.symm⟩
    rw [compatibleWindowPatchedKernel_zero_outside T W K cover (x,y) hq,
      compatibleWindowPatchedKernel_zero_outside T W K cover (y,x) hflip]

include hInside hAgree hSmooth in
theorem compatibleWindowPatchedKernel_measurable (hT : IsOpen T) : Measurable G := by
  classical
  have hO := regularOffDiagonal_isOpen T hT
  have he : (OffDiagonal T).piecewise G (fun _ => 0)=G := by
    funext q
    by_cases hq : q∈OffDiagonal T
    · exact piecewise_eq_of_mem _ _ _ hq
    · rw [piecewise_eq_of_notMem _ _ _ hq,
        compatibleWindowPatchedKernel_zero_outside T W K cover q hq]
  rw [←he]
  exact (compatibleWindowPatchedKernel_contDiffOn T W K cover hInside hAgree hSmooth).continuousOn.measurable_piecewise
    continuousOn_const hO.measurableSet

include cover hInside hAgree hSmooth hSym in
theorem exists_actual_compatible_window_kernel_patch (hT : IsOpen T) :
    ∃ H : (Space (m+1))×(Space (m+1))→ℝ,
      (∀ i,EqOn H (K i) (OffDiagonal (W i : Set (Space (m+1))))) ∧
      ContDiffOn ℝ ∞ H (OffDiagonal T) ∧ Measurable H ∧
      (∀ x y,H (x,y)=H (y,x)) ∧ ∀ q,q∉OffDiagonal T → H q=0 := by
  refine ⟨G,compatibleWindowPatchedKernel_eq_on_window T W K cover hInside hAgree,
    compatibleWindowPatchedKernel_contDiffOn T W K cover hInside hAgree hSmooth,
    compatibleWindowPatchedKernel_measurable T W K cover hInside hAgree hSmooth hT,
    compatibleWindowPatchedKernel_symmetric T W K cover hInside hAgree hSym,
    compatibleWindowPatchedKernel_zero_outside T W K cover⟩

end WeightedCalderon.PhysicalExterior
