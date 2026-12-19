module
public import PhysicalParametricChartExtension
public import NativeParametricMetricLayers
public import Proof.Manuscript.MovingTrace.ParametricTrialWave

/-! Actual joint smooth compact physical trials from the published parametric
transport polynomials. The common physical support, the entire chart readout
and the exact boundary oscillation are proved from the real chart and tube.
No smooth physical trial, trace or residual certificate is an input.
Codex AI. Reuses attributed OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc (BSD-3-Clause) layer proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem parametric_finiteWave_tsupport_subset
    {U : Set (P × X n)} (hU : IsOpen U)
    (B : ParametricLayerCoefficients (n := n) U)
    {K : Set (P × X n)} (hK : IsClosed K)
    (a : P × X n → ℂ) (ha : ContDiffOn ℝ ∞ a U)
    (ha0 : ∀ q∉K,a q=0) (η : ℝ → ℝ)
    (phase : P × X n → ℝ) (M : ℕ) (h : ℝ) :
    tsupport (B.finiteWave a η phase M h) ⊆ K ×ˢ tsupport η := by
  apply closure_minimal ?_ (hK.prod (isClosed_tsupport η))
  intro q hq
  by_contra hout
  have hz (j : ℕ) :
      cutoffProfileFamily η B.kappa (B.layerPolynomial a j) h q=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact hout ((cutoffProfileFamily_tsupport_subset η B.kappa _ h hK
      (B.layerPolynomial_properties hU hK a ha ha0 j).2.2) hm)
  exact hq (by simp only [ParametricLayerCoefficients.finiteWave,hz,mul_zero,
    Finset.sum_const_zero])

def physicalParametricLayerTrial
    {U : Set (P × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (a : P × X n → ℂ) (η : ℝ → ℝ) (phase : P × X n → ℝ)
    (M : ℕ) (h : ℝ) (q : P × X (n+1)) : ℂ :=
  physicalChartZeroExtension Ψ
    (fun z => B.finiteWave a η phase M h
      ((q.1,(signedLayerCoordinates.symm z).1),(signedLayerCoordinates.symm z).2)) q.2

theorem physicalParametricLayerTrial_joint_smooth_and_support
    {U : Set (P × X n)} (hU : IsOpen U)
    (B : ParametricLayerCoefficients (n := n) U)
    {K₀ : Set (P × X n)} (hK₀ : IsClosed K₀) (hK₀U : K₀⊆U)
    (a : P × X n → ℂ) (ha : ContDiffOn ℝ ∞ a U)
    (ha0 : ∀ q∉K₀,a q=0)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    {K : Set (X n)} (hK : IsCompact K) (hProj : ∀ q∈K₀,q.2∈K)
    (η : ContDiffBump (0 : ℝ))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' Ψ.source)
    (phase : P × X n → ℝ) (hp : ContDiff ℝ ∞ phase)
    (M : ℕ) (h : ℝ) :
    ContDiff ℝ ∞ (physicalParametricLayerTrial B Ψ a η phase M h) ∧
    IsCompact (Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut))) ∧
    ∀ p,tsupport (fun x => physicalParametricLayerTrial B Ψ a η phase M h (p,x))
      ⊆ Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)) := by
  let L := signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)
  let v : P × X (n+1) → ℂ := fun q =>
    B.finiteWave a η phase M h
      ((q.1,(signedLayerCoordinates.symm q.2).1),(signedLayerCoordinates.symm q.2).2)
  have hMap : ContDiff ℝ ∞ (fun q : P × X (n+1) =>
      ((q.1,(signedLayerCoordinates.symm q.2).1),(signedLayerCoordinates.symm q.2).2)) :=
    (contDiff_fst.prodMk
      ((signedLayerCoordinates.symm.contDiff.comp contDiff_snd).fst)).prodMk
      ((signedLayerCoordinates.symm.contDiff.comp contDiff_snd).snd)
  have hv : ContDiff ℝ ∞ v :=
    (B.finiteWave_joint_contDiff hU hK₀ hK₀U a ha ha0 η η.contDiff hp M h).comp hMap
  have hL : IsCompact L :=
    (hK.prod isCompact_Icc).image signedLayerCoordinates.continuous
  have hLO : L⊆Ψ.source := by
    rintro z ⟨w,hw,rfl⟩
    exact hTube hw
  have hv0 : ∀ p z,z∉L → v (p,z)=0 := by
    intro p z hz
    by_contra hvz
    change B.finiteWave a η phase M h
      ((p,(signedLayerCoordinates.symm z).1),(signedLayerCoordinates.symm z).2) ≠ 0 at hvz
    have hs := parametric_finiteWave_tsupport_subset hU B hK₀ a ha ha0 η phase M h
      (subset_tsupport _ hvz)
    apply hz
    refine ⟨signedLayerCoordinates.symm z,⟨hProj _ hs.1,?_⟩,
      signedLayerCoordinates.apply_symm_apply z⟩
    have ht := hs.2
    rw [η.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero] at ht
    exact abs_le.mp ht
  exact ⟨physicalChartZeroExtension_joint_contDiff Ψ hΨi v hv L hL hLO hv0,
    physicalChartZeroExtension_common_compact_support Ψ v L hL hLO hv0⟩

theorem physicalParametricLayerTrial_on_chart
    {U : Set (P × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (a : P × X n → ℂ) (η : ℝ → ℝ) (phase : P × X n → ℝ)
    (M : ℕ) (h : ℝ) (p : P) {z : X (n+1)} (hz : z∈Ψ.source) :
    physicalParametricLayerTrial B Ψ a η phase M h (p,Ψ z)=
      B.finiteWave a η phase M h
        ((p,(signedLayerCoordinates.symm z).1),(signedLayerCoordinates.symm z).2) :=
  physicalChartZeroExtension_on_chart Ψ _ hz

theorem physicalParametricLayerTrial_on_face
    {U : Set (P × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (a : P × X n → ℂ) (η : ℝ → ℝ) (hη : η 0=1)
    (phase : P × X n → ℝ) (M : ℕ) (h : ℝ) (p : P)
    {y : X n} (hy : signedLayerCoordinates (y,0)∈Ψ.source) :
    physicalParametricLayerTrial B Ψ a η phase M h
      (p,Ψ (signedLayerCoordinates (y,0)))=
      Complex.exp (Complex.I * (phase (p,y) / h : ℝ)) * a (p,y) := by
  rw [physicalParametricLayerTrial_on_chart B Ψ a η phase M h p hy,
    signedLayerCoordinates.symm_apply_apply]
  exact B.finiteWave_face a η hη phase M h (p,y)

end WeightedCalderon.GreenSource
