module
public import ActualSchwartzPhysicalPlaneDN

/-! Literal compact physical lift of a Schwartz coordinate datum, with its
actual global smoothness/support and exact physical-face value. The physical
normal cutoff equals one at zero. No boundary-lift certificate is supplied.
Codex AI; actual chart zero extension reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open scoped ContDiff SchwartzMap
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def physicalCompactSchwartzBoundaryLift
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (ζ : X n → ℂ) (η : ℝ → ℝ) (f : 𝓢(X n,ℂ)) (x : X (n+1)) : ℂ :=
  physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 (0,x)*
    f ((signedLayerCoordinates.symm (E.symm x)).1)

theorem physicalCompactSchwartzBoundaryLift_smooth_compact
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (f : 𝓢(X n,ℂ)) :
    ContDiff ℝ ∞ (physicalCompactSchwartzBoundaryLift E ζ η f) ∧
      HasCompactSupport (physicalCompactSchwartzBoundaryLift E ζ η f) := by
  obtain ⟨hS,hK,hSupp⟩ := physicalSimplePlaneLift_joint_smooth_and_support
    E hEi.contDiffOn (fun q : X n × X n => ζ q.2) (hζ.comp contDiff_snd)
      hζc (fun ν y hy => show ζ y=0 from image_eq_zero_of_notMem_tsupport hy) η hTube 1
  let b := fun x => physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 (0,x)
  have hb : ContDiff ℝ ∞ b := hS.comp (contDiff_const.prodMk contDiff_id)
  have hbc : HasCompactSupport b := hK.of_isClosed_subset (isClosed_tsupport b) (hSupp 0)
  refine ⟨hb.mul (f.smooth'.comp ((signedLayerCoordinates.symm.contDiff.comp hEi).fst)),?_⟩
  exact hbc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left

theorem physicalCompactSchwartzBoundaryLift_on_face
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (ζ : X n → ℂ) (η : ContDiffBump (0:ℝ)) (f : 𝓢(X n,ℂ))
    (y : X n) (hy : signedLayerCoordinates (y,(0:ℝ))∈E.source) :
    physicalCompactSchwartzBoundaryLift E ζ η f (E (signedLayerCoordinates (y,0)))=ζ y*f y := by
  unfold physicalCompactSchwartzBoundaryLift physicalSimplePlaneLift
  rw [physicalChartZeroExtension_on_chart E _ hy,E.left_inv hy]
  simp only [nativeSimplePlaneLift,signedLayerCoordinates.symm_apply_apply,
    ParametricLayerCoefficients.planePhase,PiLp.zero_apply,zero_mul,Finset.sum_const_zero,
    zero_div,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
    η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le),
    Complex.ofReal_one,one_mul]

theorem physicalCompactSchwartzBoundaryLift_zero_off_target
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (ζ : X n → ℂ) (η : ℝ → ℝ) (f : 𝓢(X n,ℂ))
    (x : X (n+1)) (hx : x∉E.target) :
    physicalCompactSchwartzBoundaryLift E ζ η f x=0 := by
  simp only [physicalCompactSchwartzBoundaryLift,physicalSimplePlaneLift,
    physicalChartZeroExtension,indicator_of_notMem hx,zero_mul]

end WeightedCalderon.GreenSource
