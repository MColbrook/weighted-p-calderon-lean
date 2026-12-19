module
public import FlatFacePositiveNormalSide
/-! Local side preservation from a genuine smooth identity first
derivative and actual flat-face fixing. The positive normal derivative
budget is CONSTRUCTED from continuity, before applying the real
vertical-segment mean-value proof. Codex AI;
pinned Mathlib derivative continuity and true height geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter Metric CalderonN
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem exists_flat_face_positive_side_of_identity_derivative
    {Ω : Set E} (hΩ : IsOpen Ω) (P : E) (hPΩ : P∈Ω)
    (hP : P (Fin.last m)=0)
    (f : E→E) (hf : ContDiffOn ℝ ∞ f Ω)
    (hD : fderiv ℝ f P=ContinuousLinearMap.id ℝ E)
    (hFace : ∀ y∈Ω,y (Fin.last m)=0→f y (Fin.last m)=0) :
    ∃ R : ℝ,0<R ∧ ball P R⊆Ω ∧
      ∀ x∈ball P R,0<x (Fin.last m)→0<f x (Fin.last m) := by
  let v : E:=EuclideanSpace.single (Fin.last m) 1
  let α : E→ℝ:=fun y => (fderiv ℝ f y v) (Fin.last m)
  have hCF:ContinuousAt (fderiv ℝ f) P:=
    (hf.contDiffAt (hΩ.mem_nhds hPΩ)).continuousAt_fderiv (by simp)
  have hCα : ContinuousAt α P:=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).continuous.continuousAt.comp
      (hCF.clm_apply continuousAt_const)
  have hαP : 0<α P:=by simp [α,hD,v]
  have hNear : {y : E | y∈Ω ∧ 0<α y}∈𝓝 P:=
    inter_mem (hΩ.mem_nhds hPΩ) (hCα.eventually (isOpen_Ioi.mem_nhds hαP))
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.mp hNear
  let R : ℝ:=r/4
  have hR : 0<R:=by dsimp only [R];positivity
  have hFour : 4*R=r:=by dsimp only [R];ring
  have hFourΩ : ball P (4*R)⊆Ω:=by
    rw [hFour]
    exact fun _ hx => (hBall hx).1
  have hSmall : ball P R⊆ball P (4*R):=
    ball_subset_ball (by linarith only [hR.le])
  refine ⟨R,hR,hSmall.trans hFourΩ,?_⟩
  apply flat_face_positive_side_of_positive_normal_derivative P hP R hR f
    (hf.mono hFourΩ) (fun y hy => hFace y (hFourΩ hy))
  intro y hy
  have hpos:=(hBall (show y∈ball P r from hFour ▸ hy)).2
  exact hpos

end WeightedCalderon.PhysicalExterior
