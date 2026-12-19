module
public import PhysicalParametricChartExtension
public import PhysicalLayerBoundaryDatumInvariance
public import PhysicalPlaneDephase

/-! A genuine compact physical plane-wave lift with no growing exterior
normal exponential. Its ENTIRE true frontier datum agrees with every actual
transport trial. This lift is used for actual Fourier reconstruction of the
weak DN operator; polynomial H1 growth is proved separately. Codex AI
Codex AI; actual chart zero extension and face geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def nativeSimplePlaneLift (a : X n × X n → ℂ) (η : ℝ → ℝ) (h : ℝ)
    (q : X n × X (n+1)) : ℂ :=
  (η (signedLayerCoordinates.symm q.2).2 : ℂ)*
    Complex.exp (Complex.I *
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)
        (q.1,(signedLayerCoordinates.symm q.2).1)/h : ℝ))*
      a (q.1,(signedLayerCoordinates.symm q.2).1)

def physicalSimplePlaneLift
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (a : X n × X n → ℂ) (η : ℝ → ℝ) (h : ℝ) (q : X n × X (n+1)) : ℂ :=
  physicalChartZeroExtension E (fun z => nativeSimplePlaneLift a η h (q.1,z)) q.2

theorem physicalSimplePlaneLift_joint_smooth_and_support
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hEi : ContDiffOn ℝ ∞ E.symm E.target)
    (a : X n × X n → ℂ) (ha : ContDiff ℝ ∞ a)
    {K : Set (X n)} (hK : IsCompact K) (ha0 : ∀ ν y,y∉K → a (ν,y)=0)
    (η : ContDiffBump (0:ℝ))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (h : ℝ) :
    ContDiff ℝ ∞ (physicalSimplePlaneLift E a η h) ∧
    IsCompact (E '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut))) ∧
    ∀ ν,tsupport (fun x => physicalSimplePlaneLift E a η h (ν,x))⊆
      E '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)) := by
  let L := signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)
  have hRead : ContDiff ℝ ∞ (fun q : X n × X (n+1) =>
      (q.1,(signedLayerCoordinates.symm q.2).1)) :=
    contDiff_fst.prodMk (signedLayerCoordinates.symm.contDiff.comp contDiff_snd).fst
  have ht : ContDiff ℝ ∞ (fun q : X n × X (n+1) => (signedLayerCoordinates.symm q.2).2) :=
    (signedLayerCoordinates.symm.contDiff.comp contDiff_snd).snd
  have hv : ContDiff ℝ ∞ (nativeSimplePlaneLift a η h) :=
    ((Complex.ofRealCLM.contDiff.comp (η.contDiff.comp ht)).mul
      ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
        (((ParametricLayerCoefficients.planePhase_contDiff contDiff_id).comp hRead).div_const h))).cexp).mul
          (ha.comp hRead)
  have hL : IsCompact L := (hK.prod isCompact_Icc).image signedLayerCoordinates.continuous
  have hLO : L⊆E.source := by rintro z ⟨w,hw,rfl⟩;exact hTube hw
  have hv0 : ∀ ν z,z∉L → nativeSimplePlaneLift a η h (ν,z)=0 := by
    intro ν z hz
    by_cases hy : (signedLayerCoordinates.symm z).1∈K
    · have ht : (signedLayerCoordinates.symm z).2∉Icc (-η.rOut) η.rOut :=
        fun ht => hz ⟨signedLayerCoordinates.symm z,⟨hy,ht⟩,signedLayerCoordinates.apply_symm_apply z⟩
      have hOut : η.rOut≤|(signedLayerCoordinates.symm z).2| := by
        by_contra! hlt
        exact ht ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩
      have hη : η (signedLayerCoordinates.symm z).2=0 :=
        η.zero_of_le_dist (by simpa only [Real.dist_eq,sub_zero] using hOut)
      simp only [nativeSimplePlaneLift,hη,Complex.ofReal_zero,zero_mul]
    · simp only [nativeSimplePlaneLift,ha0 ν _ hy,mul_zero]
  exact ⟨physicalChartZeroExtension_joint_contDiff E hEi (nativeSimplePlaneLift a η h) hv L hL hLO hv0,
    physicalChartZeroExtension_common_compact_support E (nativeSimplePlaneLift a η h) L hL hLO hv0⟩

end WeightedCalderon.GreenSource
