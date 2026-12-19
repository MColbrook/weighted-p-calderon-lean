module
public import RelativeSmoothBoundaryScalarAmbientExtension
public import CompactPositiveMetricNeighborhood
public import CompactSmoothMetricExtension
import Mathlib.Tactic
/-! A genuine one-sided regular boundary metric constructs ONE global smooth
SPD model on a whole frontier collar. Each entry is truly extended from the
closed domain; symmetry and positivity are derived before a single compact
cutoff. No metric extension or positive-width certificate is input.
Codex AI, reusing the attributed scalar extension and compact matrix proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.InterfaceGluing
open WeightedCalderon.ConductivityMetric
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_global_smooth_metric_model_of_relative_boundary_metric
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hΓO : frontier (D.carrier : Set (Space (m+1)))⊆O)
    (g : MetricField (m+1))
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x => g x i j)
      (closure (D.carrier : Set (Space (m+1)))∩O))
    (hSym : ∀ x∈closure (D.carrier : Set (Space (m+1)))∩O,(g x).IsSymm)
    (hPos : ∀ x∈frontier (D.carrier : Set (Space (m+1))),(g x).PosDef) :
    ∃ (V : Set (Space (m+1))) (G : MetricField (m+1)),
      IsOpen V ∧ frontier (D.carrier : Set (Space (m+1)))⊆V ∧ V⊆O ∧
      SmoothMetric univ G ∧
      EqOn G g (closure (D.carrier : Set (Space (m+1)))∩V) := by
  classical
  have hExt (i j : Fin (m+1)) :=
    exists_ambient_smooth_scalar_near_entire_frontier
      D O hO hΓO (fun x => g x i j) (hg i j)
  choose W hW hΓW hWO F hF hFC hFO hEq using hExt
  let U := ⋂ i : Fin (m+1),⋂ j : Fin (m+1),W i j
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => hW i j
  have hΓU : frontier (D.carrier : Set (Space (m+1)))⊆U := by
    intro x hx
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun j => hΓW i j hx
  have hUW (i j : Fin (m+1)) : U⊆W i j := by
    intro x hx
    exact mem_iInter.mp (mem_iInter.mp hx i) j
  have hUO : U⊆O := (hUW (Fin.last m) (Fin.last m)).trans (hWO _ _)
  let B (x : Space (m+1)) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
    fun i j => (F i j x+F j i x)/2
  have hB : ContDiff ℝ ∞ B :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      ((hF i j).add (hF j i)).div_const 2
  have hBSym (x : Space (m+1)) : (B x).IsSymm := by
    apply Matrix.IsSymm.ext_iff.mpr
    intro i j
    dsimp only [B]
    ring
  have hBEq : EqOn B g (closure (D.carrier : Set (Space (m+1)))∩U) := by
    intro x hx
    ext i j
    change (F i j x+F j i x)/2=g x i j
    rw [hEq i j ⟨hx.1,hUW i j hx.2⟩,hEq j i ⟨hx.1,hUW j i hx.2⟩]
    change (g x i j+g x j i)/2=g x i j
    rw [(hSym x ⟨hx.1,hUO hx.2⟩).apply i j]
    ring
  have hΓCompact : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hBPos : ∀ x∈frontier (D.carrier : Set (Space (m+1))),(B x).PosDef := by
    intro x hx
    rw [hBEq ⟨frontier_subset_closure hx,hΓU hx⟩]
    exact hPos x hx
  obtain ⟨P,hP,hΓP,hPosP⟩ :=
    exists_positive_metric_neighborhood
      (frontier (D.carrier : Set (Space (m+1)))) hΓCompact B hB.continuous hBSym hBPos
  have hLocal : SmoothMetric (U∩P) B :=
    ⟨fun i j => (contDiff_pi.mp (contDiff_pi.mp hB i) j).contDiffOn,
      fun x hx => hPosP x hx.2⟩
  obtain ⟨V,G,hV,hΓV,hVUP,hG,hGB⟩ := exists_global_smoothMetric_near_compact
    (U∩P) (hU.inter hP) B hLocal
    (frontier (D.carrier : Set (Space (m+1)))) hΓCompact
    (fun x hx => ⟨hΓU hx,hΓP hx⟩)
  refine ⟨V,G,hV,hΓV,(fun x hx => hUO (hVUP hx).1),hG,?_⟩
  intro x hx
  exact (hGB hx.2).trans (hBEq ⟨hx.1,(hVUP hx.2).1⟩)

end WeightedCalderon.GreenSource
