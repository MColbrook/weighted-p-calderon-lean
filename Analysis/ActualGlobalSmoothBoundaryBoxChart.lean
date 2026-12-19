module
public import ActualGlobalSmoothGraphHomeomorph
/-! A genuine global smooth chart at an ORIGINAL smooth-domain boundary point,
centered in sup-norm coordinates. A positive CLOSED coordinate box has its
entire inverse image in the prescribed open room, with the exact positive
normal side condition. No chart or boundary regularity certificate input.
Codex AI; attributed PDEAtlas triangular chart and Mathlib CLE reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundaryGeometry
open Filter Metric Set SobolevSpace.Boundary
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_global_smooth_boundary_box_chart
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (P : Space (m+1))
    (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (O : Set (Space (m+1))) (hO : IsOpen O) (hPO : P ∈ O) :
    ∃ e : Space (m+1) ≃ₜ (Fin (m+1)→ℝ),∃ r : ℝ,0<r ∧
      ContDiff ℝ (⊤ : ℕ∞) e ∧ ContDiff ℝ (⊤ : ℕ∞) e.symm ∧
      e P=0 ∧
      e.symm '' closedBall (0 : Fin (m+1)→ℝ) r ⊆ O ∧
      ∀ y ∈ closedBall (0 : Fin (m+1)→ℝ) r,
        e.symm y ∈ D.carrier ↔ 0<y (Fin.last m) := by
  letI : Fact (0 < m + 1) := ⟨by omega⟩
  obtain ⟨A,g,s,hs,hPs,hg,hValue,hSide⟩ :=
    D.smoothBoundary.hasContDiffGraphBoundary P hP
  obtain ⟨old,hOld,hOldInv,hNormal,hOldSide⟩ :=
    exists_actual_global_smooth_graph_homeomorph A hg hs hPs hValue hSide
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)
  let e0 := old.trans L.toHomeomorph
  let e := e0.trans (Homeomorph.addRight (-e0 P))
  have he : ContDiff ℝ (⊤ : ℕ∞) e := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => L (old x)+(-L (old P)))
    exact (L.contDiff.comp hOld).add contDiff_const
  have hInvAdd (y : Fin (m+1)→ℝ) :
      (Homeomorph.addRight (-e0 P)).symm y=y+e0 P := by
    apply (Homeomorph.addRight (-e0 P)).injective
    rw [Homeomorph.apply_symm_apply]
    change y=(y+e0 P)+(-e0 P)
    rw [add_assoc,add_neg_cancel,add_zero]
  have he' : ContDiff ℝ (⊤ : ℕ∞) e.symm := by
    have hComp : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : Fin (m+1)→ℝ => old.symm (L.symm (y+L (old P)))) :=
      hOldInv.comp (L.symm.contDiff.comp (contDiff_id.add contDiff_const))
    have hEq : (e.symm : (Fin (m+1)→ℝ)→Space (m+1))=
        (fun y => old.symm (L.symm (y+L (old P)))) := by
      funext y
      change old.symm (L.symm ((Homeomorph.addRight (-e0 P)).symm y))=_
      rw [hInvAdd]
      rfl
    rw [hEq]
    exact hComp
  have hCenter : e P=0 := by
    change L (old P)+(-L (old P))=0
    exact add_neg_cancel _
  have hFlat : ∀ᶠ x in 𝓝 P,
      x ∈ D.carrier ↔ 0<(e x) (Fin.last m) := by
    filter_upwards [hOldSide] with x hx
    change x ∈ D.carrier ↔ 0<(old x) (Fin.last m) at hx
    change x ∈ D.carrier ↔
      0<((old x) (Fin.last m)+(-(old P) (Fin.last m)))
    simpa only [hNormal,neg_zero,add_zero] using hx
  have hInvZero : e.symm 0=P := by
    rw [←hCenter,e.symm_apply_apply]
  have ht : Tendsto e.symm (𝓝 0) (𝓝 P) := by
    have ht0 : Tendsto e.symm (𝓝 (0 : Fin (m+1)→ℝ)) (𝓝 (e.symm 0)) :=
      e.symm.continuous.continuousAt
    rw [hInvZero] at ht0
    exact ht0
  have hNear : ∀ᶠ y in 𝓝 (0 : Fin (m+1)→ℝ),
      e.symm y ∈ O ∧ (e.symm y ∈ D.carrier ↔ 0<y (Fin.last m)) := by
    filter_upwards [ht (hO.mem_nhds hPO),ht hFlat] with y hy hyFlat
    change e.symm y ∈ D.carrier ↔ 0<(e (e.symm y)) (Fin.last m) at hyFlat
    rw [e.apply_symm_apply] at hyFlat
    exact ⟨hy,hyFlat⟩
  obtain ⟨rho,hRho,hLocal⟩ := Metric.mem_nhds_iff.mp hNear
  have hHalf : rho/2<rho := by linarith
  refine ⟨e,rho/2,by positivity,he,he',hCenter,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hLocal (Metric.closedBall_subset_ball hHalf hy)).1
  · intro y hy
    exact (hLocal (Metric.closedBall_subset_ball hHalf hy)).2

end WeightedCalderon.BoundaryGeometry
end
