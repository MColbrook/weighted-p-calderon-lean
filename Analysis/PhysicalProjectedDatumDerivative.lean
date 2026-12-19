module
public import CompactPhysicalProjectedDatum
public import NativeSmoothTangentDatum
public import ChartClassicalDatum
import Mathlib.Tactic

/-! The true derivative of the nonlinear physical projected scalar.
Only the FLAT zero-normal map is linear. The forward chart and its genuine
inverse remain nonlinear, and their actual derivative cancellation is proved
from the inverse germ. Tangential datum derivatives therefore evaluate the
actual physical scalar derivative on actual inverse-chart tangent vectors.
Codex AI; Mathlib/PDEAtlas calculus reused. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open SobolevSpace.Trace.HalfSpace
open scoped ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_zero_normal_projection_clm {m : ℕ} :
    ∃ P : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)),
      ∀ v,P v=joinTangentialNormal ((splitTangentialNormal v).1,0) := by
  let P : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m+1)))-
      (normalAxisContinuousLinearMap (n := m)).comp (EuclideanSpace.proj (Fin.last m))
  refine ⟨P,?_⟩
  intro v
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [P,normalAxisContinuousLinearMap,ContinuousLinearMap.comp_apply]
  · simp [P,normalAxisContinuousLinearMap,ContinuousLinearMap.comp_apply]

theorem actual_projected_scalar_inverse_tangent_derivative
    {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun y => E y))
    (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (f F : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin (m+1))) (hx : x∈E.source)
    (hF : F=ᶠ[nhds x] (fun y =>
      f (joinTangentialNormal ((splitTangentialNormal (E y)).1,0))))
    (i : Fin (m+1)) (hi : i≠Fin.last m) :
    fderiv ℝ F x (fderiv ℝ (fun y => E.symm y) (E x) (EuclideanSpace.single i 1))=
      PDE.partialDeriv i f (joinTangentialNormal ((splitTangentialNormal (E x)).1,0)) := by
  obtain ⟨P,hP⟩ := exists_actual_zero_normal_projection_clm (m := m)
  have hPsingle : P (EuclideanSpace.single i 1)=EuclideanSpace.single i 1 := by
    rw [hP]
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [PiLp.single_apply,Ne.symm hi]
    · simp
  have hEx : E x∈E.target := E.map_source hx
  have hRound : id=ᶠ[nhds (E x)] (fun y => E (E.symm y)) :=
    Filter.eventually_of_mem (E.open_target.mem_nhds hEx)
      (fun y hy => (E.right_inv hy).symm)
  have hInvDeriv := ((hE.differentiable_one (E.symm (E x))).hasFDerivAt.comp (E x)
    (hEi.differentiable_one (E x)).hasFDerivAt).congr_of_eventuallyEq hRound
  have hInv : (fderiv ℝ (fun y => E y) x).comp
      (fderiv ℝ (fun y => E.symm y) (E x))=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m+1))) := by
    simpa only [E.left_inv hx] using hInvDeriv.unique (hasFDerivAt_id (E x))
  have hF' : F=ᶠ[nhds x] (fun y => f (P (E y))) := by
    filter_upwards [hF] with y hy
    simpa only [hP] using hy
  have hd := ((hf.differentiable_one (P (E x))).hasFDerivAt.comp x
    (P.hasFDerivAt.comp x (hE.differentiable_one x).hasFDerivAt)).congr_of_eventuallyEq hF'
  rw [hd.fderiv]
  change fderiv ℝ f (P (E x))
    (P (fderiv ℝ (fun y => E y) x
      (fderiv ℝ (fun y => E.symm y) (E x) (EuclideanSpace.single i 1))))=_
  have hInvApply := congrArg (fun L : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m+1)) => L (EuclideanSpace.single i 1)) hInv
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hInvApply
  rw [hInvApply,hPsingle,hP]
  rfl

theorem actual_projected_scalar_tangent_derivative_le_norm
    {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun y => E y))
    (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (f F : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin (m+1))) (hx : x∈E.source)
    (hF : F=ᶠ[nhds x] (fun y =>
      f (joinTangentialNormal ((splitTangentialNormal (E y)).1,0))))
    (i : Fin (m+1)) (hi : i≠Fin.last m)
    (B : ℝ) (hB : ‖fderiv ℝ (fun y => E.symm y) (E x)‖≤B) :
    |PDE.partialDeriv i f (joinTangentialNormal ((splitTangentialNormal (E x)).1,0))|≤
      ‖fderiv ℝ F x‖*B := by
  rw [←actual_projected_scalar_inverse_tangent_derivative E hE hEi f F hf x hx hF i hi,
    ←Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ F x‖*
      ‖fderiv ℝ (fun y => E.symm y) (E x) (EuclideanSpace.single i 1)‖ :=
      (fderiv ℝ F x).le_opNorm _
    _ ≤ ‖fderiv ℝ F x‖*B := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh := (fderiv ℝ (fun y => E.symm y) (E x)).le_opNorm (EuclideanSpace.single i 1)
      have hh' : ‖fderiv ℝ (fun y => E.symm y) (E x) (EuclideanSpace.single i 1)‖≤
          ‖fderiv ℝ (fun y => E.symm y) (E x)‖ := by
        simpa only [PiLp.norm_single,norm_one,mul_one] using hh
      exact hh'.trans hB

end WeightedCalderon.CriticalRegularity
