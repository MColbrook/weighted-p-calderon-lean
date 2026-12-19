module
public import FlatFaceIdentityDerivativeSide
public import SmoothPhysicalBoundaryCharts
public import ChartBoundaryGeometry
/-! The true source smooth domain supplies its actual flattening chart.
A smooth map fixing the physical frontier, with actual identity
derivative at P, maps the true interior into itself on a constructed
open neighborhood. Positive normal derivative and every vertical
segment are derived; no side-preservation certificate is supplied.
Codex AI; attributed actual source charts,
inverse-germ calculus and pinned Mathlib mean-value proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter Metric CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem exists_physical_boundary_side_neighborhood_of_identity_derivative
    (D : SmoothBoundedDomain (m+1)) {U : Set E} (hU : IsOpen U)
    (F : E→E) (hF : ContDiffOn ℝ ∞ F U)
    (hFix : EqOn F id (U∩frontier (D.carrier : Set E)))
    (P : E) (hPU : P∈U) (hP : P∈frontier (D.carrier : Set E))
    (hD : fderiv ℝ F P=ContinuousLinearMap.id ℝ E) :
    ∃ V : Set E,IsOpen V ∧ P∈V ∧ V⊆U ∧
      MapsTo F (V∩(D.carrier : Set E)) (D.carrier : Set E) := by
  letI : NeZero (m+1):=⟨by omega⟩
  obtain ⟨e,hPe,he,hei,hSide,hZero,hJ,hJi⟩:=
    exists_smooth_flattening_chart_of_source_boundary D.carrier D.smoothBoundary P hP
  have hFP : F P=P:=hFix ⟨hPU,hP⟩
  have hFD := (hF.contDiffAt (hU.mem_nhds hPU)).differentiableAt (by simp)
  have hNear : {x : E | (x∈U ∧ x∈e.source) ∧ F x∈e.source}∈𝓝 P:=
    inter_mem (inter_mem (hU.mem_nhds hPU) (e.open_source.mem_nhds hPe))
      (hFD.continuousAt.eventually (by
        change e.source∈𝓝 (F P)
        rw [hFP]
        exact e.open_source.mem_nhds hPe))
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.mp hNear
  let M : Set E:=ball P r
  have hPM : P∈M:=mem_ball_self hr
  have hMU : M⊆U:=fun _ hx => (hBall hx).1.1
  have hMe : M⊆e.source:=fun _ hx => (hBall hx).1.2
  have hMap : MapsTo F M e.source:=fun _ hx => (hBall hx).2
  let Vc : Set E:=e '' M
  let q : E:=e P
  let f : E→E:=fun y => e (F (e.symm y))
  have hVc : IsOpen Vc:=e.isOpen_image_of_subset_source isOpen_ball hMe
  have hqVc : q∈Vc:=⟨P,hPM,rfl⟩
  have hVT : Vc⊆e.target:=by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hMe hx)
  have hInv {y : E} (hy : y∈Vc) : e.symm y∈M:=by
    obtain ⟨x,hx,rfl⟩:=hy
    simpa only [e.left_inv (hMe hx)] using hx
  have hf : ContDiffOn ℝ ∞ f Vc:=
    he.comp_contDiffOn ((hF.mono hMU).comp hei.contDiffOn (fun _ hy => hInv hy))
  have hDflat : fderiv ℝ f q=ContinuousLinearMap.id ℝ E:=by
    have hED := (he.differentiable (by simp) P).hasFDerivAt
    have hOuter : HasFDerivAt (fun x => e (F x))
        ((fderiv ℝ e P).comp (fderiv ℝ F P)) P:=by
      have ho:=((he.differentiable (by simp) (F P)).hasFDerivAt).comp P hFD.hasFDerivAt
      convert! ho using 1 <;> simp only [hFP]
    have hOuter' : HasFDerivAt (fun x => e (F x))
        ((fderiv ℝ e P).comp (fderiv ℝ F P)) (e.symm q):=by
      simpa only [q,e.left_inv hPe] using hOuter
    have hd:=hOuter'.comp q ((hei.differentiable (by simp) q).hasFDerivAt)
    have hProd:=openPartial_fderiv_inverse_product e.symm hei he q (e.map_source hPe)
    have hProd' : (fderiv ℝ e P).comp (fderiv ℝ e.symm q)=
        ContinuousLinearMap.id ℝ E:=by
      convert! hProd using 1 <;> simp only [q,OpenPartialHomeomorph.symm_symm,e.left_inv hPe]
    simpa only [f,Function.comp_def,hD,ContinuousLinearMap.comp_id,hProd'] using hd.fderiv
  have hFace : ∀ y∈Vc,y (Fin.last m)=0→f y (Fin.last m)=0:=by
    intro y hy hy0
    have hxFront : e.symm y∈frontier (D.carrier : Set E):=
      inverse_chart_face_mem_frontier (D.carrier : Set E) e (Fin.last m) hSide y ⟨hVT hy,hy0⟩
    have hfx : F (e.symm y)=e.symm y:=hFix ⟨hMU (hInv hy),hxFront⟩
    simpa only [f,hfx,e.right_inv (hVT hy)] using hy0
  obtain ⟨R,hR,hSmall,hPositive⟩:=
    exists_flat_face_positive_side_of_identity_derivative hVc q hqVc hZero f hf hDflat hFace
  let V : Set E:=M∩e ⁻¹' ball q R
  have hV : IsOpen V:=isOpen_ball.inter (isOpen_ball.preimage he.continuous)
  have hPV : P∈V:=by
    refine ⟨hPM,?_⟩
    change q∈ball q R
    exact mem_ball_self hR
  refine ⟨V,hV,hPV,(fun _ hx => hMU hx.1),?_⟩
  intro x hx
  have hxM : x∈M:=hx.1.1
  have hxPos : 0<e x (Fin.last m):=(hSide x (hMe hxM)).mp hx.2
  have hpos:=hPositive (e x) hx.1.2 hxPos
  apply (hSide (F x) (hMap hxM)).mpr
  simpa only [f,e.left_inv (hMe hxM)] using hpos

end WeightedCalderon.PhysicalExterior
