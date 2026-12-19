module
public import FiniteSmoothScalarAssembly
public import SourceExtension
import Mathlib.Tactic
/-! ONE compact ambient smooth scalar near an ENTIRE compact K, from actual
local smooth scalar germs agreeing on a prescribed set S. Genuine compact
thickening and a finite subcover are constructed before the actual partition.
The output window and support stay in the given open O. This glues actual
local chart extensions without asserting their existence for a weak PDE state.
Reuses attributed Mathlib compactness/partition proofs and project supported
smooth scalar/cutoff constructions. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_compact_smooth_scalar_extension_of_local_germs
    {n : ℕ} (K O S : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K⊆O)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hLocal : ∀ x∈K,∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ x∈U ∧ ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ∞ g U ∧ EqOn g f (S∩U)) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)),IsOpen V ∧ K⊆V ∧ V⊆O ∧
      ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F⊆O ∧
        EqOn F f (S∩V) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hAt (x : K) := hLocal x x.property
  choose U hU hxU g hg hgf using hAt
  let W (x : K) : Set E := (U x∩O)∩ball (x : E) 1
  have hW (x : K) : IsOpen (W x) := ((hU x).inter hO).inter isOpen_ball
  have hWb (x : K) : Bornology.IsBounded (W x) :=
    (show Bornology.IsBounded (ball (x : E) 1) from isBounded_ball).subset inter_subset_right
  have hKCover : K⊆⋃ x : K,W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,⟨⟨hxU ⟨x,hx⟩,hKO hx⟩,mem_ball_self zero_lt_one⟩⟩
  obtain ⟨L,hL,hKL,hLO⟩ :=
    exists_compact_between hK (isOpen_iUnion hW) hKCover
  obtain ⟨s,hs⟩ := hL.elim_finite_subcover W hW hLO
  have hCoverL : L⊆⋃ i : s,W i.val := by
    intro y hy
    rcases mem_iUnion.mp (hs hy) with ⟨i,hi⟩
    rcases mem_iUnion.mp hi with ⟨his,hyW⟩
    exact mem_iUnion.mpr ⟨⟨i,his⟩,hyW⟩
  have hReg (i : s) : ContDiffOn ℝ ∞ (g i.val) (W i.val) :=
    (hg i.val).mono (fun _ hy => hy.1.1)
  have hAgree (i : s) (y : E) (hy : y∈S∩L) (hyW : y∈W i.val) :
      g i.val y=f y :=
    hgf i.val ⟨hy.1,hyW.1.1⟩
  obtain ⟨F,hF,hFc,hEqF⟩ :=
    exists_finite_compact_smooth_scalar_assembly_on_subset
      L (S∩L) hL inter_subset_right (fun i : s => W i.val)
      (fun i => hW i.val) (fun i => hWb i.val) hCoverL
      (fun i : s => g i.val) hReg f hAgree
  obtain ⟨χ,Vc,hχ,hχc,hχO,hVc,hKVc,hVcO,hχone,_hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K O hK hO hKO
  refine ⟨interior L∩Vc,isOpen_interior.inter hVc,
    (fun x hx => ⟨hKL hx,hKVc hx⟩),(fun _ hx => hVcO hx.2),
    (fun x => χ x*F x),hχ.mul hF,hχc.mul_right,
    tsupport_mul_subset_left.trans hχO,?_⟩
  intro x hx
  change χ x*F x=f x
  rw [hχone hx.2.2,one_mul]
  exact hEqF ⟨hx.1,interior_subset hx.2.1⟩

end WeightedCalderon.InterfaceGluing
