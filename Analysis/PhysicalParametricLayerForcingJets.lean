module
public import ActualMetricSplitResidualRegularity
public import ActualParametricMetricForcingIdentity
public import PhysicalSignedInwardCompact
public import PhysicalComplexMatrixResidual
public import CompactPhysicalResidualJets

/-! Actual all-order rapid physical conductivity forcing on the REAL closure.
The true local chart, its side, the physical density and actual inverse metric
produce the bound. The complete inward compact tube and its normal segments,
all cutoff derivative hypotheses, and coordinate/density jet budgets are
derived. The forcing is the literal real/imaginary negative divergence of the
genuine compact physical trial. No physical residual or desired jet estimate
is a hypothesis. Codex AI; attributed native transport,
chart covariance, compactness and Mathlib composition calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalParametricLayerTrial_actual_forcing_rapid_closure_jets
    (Ω : Set (X (n+1))) (hn : 2 < n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source)
    (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (hSide : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0<z 0)
    (hG : SmoothMetric Ψ.source (pullbackMetric (conductivityMetricField A) Ψ))
    (hNorm : HasNormalMetricBlock 0
      (pullbackMetric (conductivityMetricField A) Ψ) Ψ.source)
    {K₀ : Set (X n × X n)} (hK₀ : IsClosed K₀)
    (hK₀U : K₀⊆actualMetricLayerBase Ψ.source)
    (a : X n × X n → ℂ)
    (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase Ψ.source))
    (ha0 : ∀ q∉K₀,a q=0)
    {K : Set (X n)} (hK : IsCompact K) (hProj : ∀ q∈K₀,q.2∈K)
    (η : ContDiffBump (0 : ℝ))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ.source)
    {F : Set (X n)} (hF : IsCompact F) (hF0 : ∀ ν∈F,ν≠0)
    (R N : ℕ) :
    let B := actualMetricParametricLayerCoefficients Ψ.open_source
      (pullbackMetric (conductivityMetricField A) Ψ) hG
    let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) (R+2*N+1) h
    ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0<h → h≤1 →
      ∀ ν∈F,∀ x∈closure Ω,∀ j≤N,
        ‖iteratedFDeriv ℝ j (complexMatrixResidual A (τ h)) (ν,x)‖≤C*h^R := by
  let g := pullbackMetric (conductivityMetricField A) Ψ
  let B := actualMetricParametricLayerCoefficients Ψ.open_source g hG
  let phase := ParametricLayerCoefficients.planePhase (fun ν : X n => ν)
  let M := R+2*N+1
  let τ (h : ℝ) := physicalParametricLayerTrial B Ψ a η phase M h
  let w (h : ℝ) := B.finiteWave a η phase M h
  let A' := fun q : (X n × X n) × ℝ => Matrix.of
    (fun i j : Fin n => (((g (signedLayerCoordinates (q.1.2,q.2)))⁻¹ i.succ j.succ : ℝ) : ℂ))
  let τ' := fun q : (X n × X n) × ℝ =>
    ((-2*laplaceFirstCoeff g (signedLayerCoordinates (q.1.2,q.2)) 0 : ℝ) : ℂ)
  let b' := fun q : (X n × X n) × ℝ => fun i : Fin n =>
    (laplaceFirstCoeff g (signedLayerCoordinates (q.1.2,q.2)) i.succ : ℂ)
  let res (h : ℝ) := jointSplitOperator A' τ' b' (w h)
  let L := signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)
  let Kp := Ψ '' L
  let Jp := F ×ˢ (Kp ∩ closure Ω)
  let Jn := (F ×ˢ K) ×ˢ Icc (0 : ℝ) η.rOut
  let U := (univ : Set (X n)) ×ˢ Ψ.target
  let T : X n × X (n+1) → (X n × X n) × ℝ := fun q =>
    ((q.1,(signedLayerCoordinates.symm (Ψ.symm q.2)).1),
      (signedLayerCoordinates.symm (Ψ.symm q.2)).2)
  let c : X n × X (n+1) → ℂ := fun q =>
    (chartVolume (conductivityMetricField A) q.2 : ℂ)
  have hPhase : ContDiff ℝ ∞ phase :=
    ParametricLayerCoefficients.planePhase_contDiff contDiff_id
  have hTrials (h : ℝ) := physicalParametricLayerTrial_joint_smooth_and_support
    (actualMetricLayerBase_open Ψ.open_source) B hK₀ hK₀U a ha ha0
    Ψ hΨi hK hProj η hTube phase hPhase M h
  have hKp : IsCompact Kp := (hTrials 0).2.1
  have hSupp (h : ℝ) : ∀ ν x,x∉Kp → τ h (ν,x)=0 := by
    intro ν x hx
    have ht : x∉tsupport (fun y => τ h (ν,y)) :=
      fun hm => hx ((hTrials h).2.2 ν hm)
    have hz := image_eq_zero_of_notMem_tsupport ht
    exact hz
  obtain ⟨hKpCl,hKpTarget,hInward⟩ :=
    physical_compact_tube_preimage_inward Ω Ψ hSide hK η hTube
  have hJp : IsCompact Jp := hF.prod hKpCl
  have hU : IsOpen U := isOpen_univ.prod Ψ.open_target
  have hJpU : Jp⊆U := fun q hq => ⟨mem_univ _,hKpTarget hq.2⟩
  have hInv : ContDiffOn ℝ ∞ (fun q : X n × X (n+1) => Ψ.symm q.2) U :=
    hΨi.comp contDiffOn_snd (fun _ hq => hq.2)
  have hSigned := signedLayerCoordinates.symm.contDiff.comp_contDiffOn hInv
  have hT : ContDiffOn ℝ ∞ T U :=
    (contDiffOn_fst.prodMk hSigned.fst).prodMk hSigned.snd
  have hTV : MapsTo T U (actualMetricLayerDomain Ψ.source) := by
    intro q hq
    change signedLayerCoordinates
      ((signedLayerCoordinates.symm (Ψ.symm q.2)).1,
        (signedLayerCoordinates.symm (Ψ.symm q.2)).2)∈Ψ.source
    rw [Prod.mk.eta,signedLayerCoordinates.apply_symm_apply]
    exact Ψ.map_target hq.2
  have hc : ContDiffOn ℝ ∞ c U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_univ.mp (contDiffOn_metric_volume
        (smoothMetric_conductivity A hA.1 hA.2))).comp_contDiffOn contDiffOn_snd)
  have hJn : IsCompact Jn := (hF.prod hK).prod isCompact_Icc
  have hFK : F ×ˢ K⊆actualMetricLayerBase Ψ.source := by
    rintro ⟨ν,y⟩ ⟨hν,hy⟩
    refine ⟨?_,hTube ⟨hy,?_,?_⟩⟩
    · simpa only [mem_compl_iff,mem_singleton_iff] using hF0 ν hν
    · exact neg_nonpos.mpr η.rOut_pos.le
    · exact η.rOut_pos.le
  have hTJ : MapsTo T Jp Jn := by
    intro q hq
    have hp := hInward q.2 hq.2
    exact ⟨⟨hq.1,hp.1⟩,hp.2⟩
  have hNative := actualMetricParametricLayerCoefficients_inward_bump_residual_order
    Ψ.open_source g hG (hF.prod hK) hFK hK₀ hK₀U a ha ha0 hJn
    (fun _ hq => hq.1) (fun _ hq => hq.2.1)
    (fun q hq s hs => signed_inward_segment_mem_tube η Ψ hTube hq.1.2 hq.2 hs)
    η R N
  obtain ⟨C,hC,hNativeBound⟩ := hNative.2
  obtain ⟨D,hD,hCompose⟩ := exists_compact_weighted_local_pullback_jet_budget
    hU (actualMetricLayerDomain_open Ψ.open_source) hJp hJpU T hT hTV c hc N
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro h hh hh1 ν hν x hx j hj
  have hw : ContDiff ℝ ∞ (w h) :=
    B.finiteWave_joint_contDiff (actualMetricLayerBase_open Ψ.open_source)
      hK₀ hK₀U a ha ha0 η η.contDiff hPhase M h
  have hRes : ContDiffOn ℝ ∞ (res h) (actualMetricLayerDomain Ψ.source) :=
    actualMetricSplitResidual_joint_contDiffOn Ψ.open_source g hG (w h) hw
  have hτ : ContDiff ℝ ∞ (τ h) := (hTrials h).1
  have hEq : EqOn (complexMatrixResidual A (τ h))
      (fun q => c q*res h (T q)) U := by
    intro q hq
    let z := Ψ.symm q.2
    let s := signedLayerCoordinates.symm z
    have hz : signedLayerCoordinates (s.1,s.2)∈Ψ.source := by
      rw [Prod.mk.eta,signedLayerCoordinates.apply_symm_apply]
      exact Ψ.map_target hq.2
    let φ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℂ) :=
      ⟨(fun y => τ h (q.1,y)),hτ.comp (contDiff_const.prodMk contDiff_id),
        hKp.of_isClosed_subset (isClosed_tsupport _) ((hTrials h).2.2 q.1),subset_univ _⟩
    have hid := physicalParametricLayerTrial_matrix_forcing_on_chart
      hn A hA Ψ hΨ hΨi hG hNorm hK₀ hK₀U a ha ha0 η η.contDiff M h q.1 φ rfl s.1 s.2 hz
    rw [←complexMatrixResidual_eq_actual_test_forcing A hA (τ h) q.1 φ rfl] at hid
    simpa only [s,z,signedLayerCoordinates.apply_symm_apply,Ψ.right_inv hq.2] using hid
  by_cases hxK : x∈Kp
  · have hq : (ν,x)∈Jp := ⟨hν,hxK,hx⟩
    have he : complexMatrixResidual A (τ h)=ᶠ[nhds (ν,x)]
        (fun q => c q*res h (T q)) :=
      Filter.mem_of_superset (hU.mem_nhds (hJpU hq)) hEq
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    have hB : ∀ q∈Jp,∀ i≤N,‖iteratedFDeriv ℝ i (res h) (T q)‖≤C*h^R := by
      intro q hq' i hi
      have ht : 0 ≤ (T q).2 := (hTJ hq').2.1
      have hDiv : -1 ≤ (T q).2/h :=
        (by linarith : (-1 : ℝ) ≤ 0).trans (div_nonneg ht hh.le)
      exact hNativeBound (T q) (hTJ hq') h hh hh1 hDiv i hi
    exact (hCompose (res h) hRes C (h^R) hC (pow_nonneg hh.le _) hB (ν,x) hq j hj).trans_eq
      (by ring)
  · have hZero := complexMatrixResidual_common_support A (τ h) hKp.isClosed (hSupp h)
    have he : complexMatrixResidual A (τ h)=ᶠ[nhds (ν,x)] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset
        ((hKp.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hxK)
        (fun q hq => hZero q.1 q.2 hq)
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j (0 : X n × X (n+1) → ℂ) (ν,x)‖≤_
    rw [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg hD hC) (pow_nonneg hh.le _)

end WeightedCalderon.GreenSource
