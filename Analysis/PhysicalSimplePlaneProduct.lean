module
public import PhysicalSimplePlaneLift
public import LinearPlaneFirstJets

/-! The actual physical compact normal-cutoff plane lift is a fixed globally
smooth compact amplitude times the literal plane exponential in the actual
total inverse-chart coordinates. No outward-growing normal trial is used.
Codex AI; actual chart zero extension, compact support
and the proved coordinate phase/inner-product identity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem exists_physical_simple_plane_compact_product
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source) :
    ∃ (b : X (n+1) → ℂ) (r : X (n+1) → X n),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ ContDiff ℝ ∞ r ∧
      (∀ x,r x=(signedLayerCoordinates.symm (E.symm x)).1) ∧
      ∀ ξ x,physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 (ξ,x)=
        b x*Complex.exp (Complex.I*(⟪ξ,r x⟫_ℝ : ℂ)) := by
  let a := fun q : X n × X n => ζ q.2
  have ha : ContDiff ℝ ∞ a := hζ.comp contDiff_snd
  obtain ⟨hS,hK,hSupp⟩ := physicalSimplePlaneLift_joint_smooth_and_support
    E hEi.contDiffOn a ha hζc (fun ν y hy => show ζ y=0 from image_eq_zero_of_notMem_tsupport hy) η hTube 1
  let b := fun x => physicalSimplePlaneLift E a η 1 (0,x)
  let r := fun x => (signedLayerCoordinates.symm (E.symm x)).1
  have hb : ContDiff ℝ ∞ b := hS.comp (contDiff_const.prodMk contDiff_id)
  have hbc : HasCompactSupport b := hK.of_isClosed_subset (isClosed_tsupport b) (hSupp 0)
  have hr : ContDiff ℝ ∞ r := (signedLayerCoordinates.symm.contDiff.comp hEi).fst
  refine ⟨b,r,hb,hbc,hr,fun _ => rfl,?_⟩
  intro ξ x
  by_cases hx : x∈E.target
  · change physicalChartZeroExtension E (fun z => nativeSimplePlaneLift a η 1 (ξ,z)) x=
      physicalChartZeroExtension E (fun z => nativeSimplePlaneLift a η 1 (0,z)) x*
        Complex.exp (Complex.I*(⟪ξ,r x⟫_ℝ : ℂ))
    unfold physicalChartZeroExtension
    rw [indicator_of_mem hx,indicator_of_mem hx]
    simp only [nativeSimplePlaneLift,a,div_one,planePhase_identity_eq_inner,
      inner_zero_left,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
    dsimp only [r,Function.comp_apply]
    ring
  · simp only [physicalSimplePlaneLift,physicalChartZeroExtension,b,
      indicator_of_notMem hx,zero_mul]

end WeightedCalderon.GreenSource
