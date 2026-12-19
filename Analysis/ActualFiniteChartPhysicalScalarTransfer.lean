module
public import ActualChartClosureHalfspaceTransfer
public import LocalFiniteOrderHalfspaceScalarExtension

/-! Genuine finite-order chart-to-physical SCALAR transfer. An ACTUAL atlas
proves closure-to-closed-upper transport; the true local inverse and actual
eta=1 core identify the SAME physical scalar. Genuine relative Ck on the
closed halfwindow constructs ONE compact ambient physical Ck scalar near P.
No closure/side/jet/ambient-extension geometry certificate is supplied.
Codex AI; attributed Mathlib/PDEAtlas actual local
homeomorphism and compact scalar extension/cutoff proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric SobolevSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_finite_chart_physical_scalar_extension
    (Ω : Set X) (A : Boundary.C1ExtensionAtlas (m+1) Ω) (j : Fin A.N)
    (k : ℕ) (P : X) (hP : P∈(A.chart j).source)
    (hE : ContDiff ℝ k (fun x => A.chart j x))
    (F d η w : X → ℝ) (hd : ContDiff ℝ k d)
    (hw : w=fun y => η y*(F ((A.chart j).symm y)-d ((A.chart j).symm y)))
    (S : Set X) (hS : IsOpen S) (hPS : A.chart j P∈S)
    (hη : EqOn η (fun _ => (1 : ℝ)) S)
    (R : ℝ) (hR : 0<R)
    (hReg : ∀ y∈closedBall (A.chart j P) R∩{x | 0≤x (Fin.last m)},
      ContDiffWithinAt ℝ k w {x | 0≤x (Fin.last m)} y) :
    ∃ (V : Set X) (Ψ : X → ℝ),
      IsOpen V ∧ P∈V ∧ V⊆(A.chart j).source ∧
      ContDiff ℝ k Ψ ∧ HasCompactSupport Ψ ∧
      tsupport Ψ⊆(A.chart j).source ∧ EqOn Ψ F (closure Ω∩V) := by
  let E := A.chart j
  let H : Set X := {x | 0≤x (Fin.last m)}
  let B := ball (E P) R∩S
  have hB : IsOpen B := isOpen_ball.inter hS
  have hEP : E P∈B := ⟨mem_ball_self hR,hPS⟩
  have hSingleton : ({E P} : Set X)⊆B := by
    intro y hy
    have hyP : y=E P := mem_singleton_iff.mp hy
    rwa [hyP]
  have hLocal : ContDiffOn ℝ k w (H∩B) := by
    intro y hy
    exact (hReg y ⟨ball_subset_closedBall hy.2.1,hy.1⟩).mono inter_subset_left
  obtain ⟨Vt,g,hVt,hEPV,hVtB,hg,hgc,hgB,hMatch,hJets⟩ :=
    exists_actual_local_finite_order_halfspace_scalar_extension (Fin.last m)
      k {E P} B isCompact_singleton hB hSingleton w hLocal
  let W := E.source∩E ⁻¹' Vt
  have hW : IsOpen W := E.open_source.inter (hVt.preimage hE.continuous)
  have hPW : P∈W := ⟨hP,hEPV (by simp)⟩
  have hRead : EqOn (fun x => g (E x)+d x) F (closure Ω∩W) := by
    intro x hx
    have hxSource : x∈E.source := hx.2.1
    have hyH : E x∈H :=
      actual_atlas_chart_maps_closure_to_closed_upper Ω A j hE.continuous ⟨hx.1,hxSource⟩
    have hyMatch : g (E x)=w (E x) := hMatch ⟨hx.2.2,hyH⟩
    have hyCore : E x∈S := (hVtB hx.2.2).2
    change g (E x)+d x=F x
    rw [hyMatch,hw]
    change η (E x)*(F (E.symm (E x))-d (E.symm (E x)))+d x=F x
    rw [hη hyCore,E.left_inv hxSource,one_mul]
    ring
  have hPK : ({P} : Set X)⊆W := by
    intro x hx
    have hxP : x=P := mem_singleton_iff.mp hx
    rwa [hxP]
  obtain ⟨ψ,V,hψ,hψc,hψW,hV,hPV,hVW,hψOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact {P} W isCompact_singleton hW hPK
  let Ψ := fun x => ψ x*(g (E x)+d x)
  have hΨ : ContDiff ℝ k Ψ :=
    (hψ.of_le (by simp)).mul ((hg.comp hE).add hd)
  have hΨc : HasCompactSupport Ψ := hψc.mul_right
  have hΨSource : tsupport Ψ⊆E.source :=
    tsupport_mul_subset_left.trans (hψW.trans inter_subset_left)
  refine ⟨V,Ψ,hV,hPV (by simp),hVW.trans inter_subset_left,hΨ,hΨc,hΨSource,?_⟩
  intro x hx
  change ψ x*(g (E x)+d x)=F x
  rw [hψOne hx.2,one_mul]
  exact hRead ⟨hx.1,hVW hx.2⟩

end WeightedCalderon.CriticalRegularity
