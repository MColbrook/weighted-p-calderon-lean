module
public import NativeParametricMetricLayers
public import Proof.Manuscript.MovingTrace.ParametricExactResidualEnvelope

/-! Genuine arbitrary-order split residual decay for layers CONSTRUCTED from
the actual local metric. Frequency remains a real nonzero smooth parameter;
all joint frequency, tangential and depth derivatives are the standard Frechet
jets. The real Taylor gaps, transport cancellation, compact positivity and
oscillatory/profile estimates are proved in the attributed pinned reusable
generic layer construction, not supplied as a residual certificate.
Codex AI. Reuses OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc (BSD-3-Clause, C. Carstea/L. Oksanen,
with upstream conformal Poisson notices retained). Physical chart lift and
canonical Poisson identification are separate applications. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem actualMetricParametricLayerCoefficients_residual_envelope
    {O : Set (X (n+1))} (hO : IsOpen O)
    (g : MetricField (n+1)) (hg : SmoothMetric O g)
    {K K₀ : Set (X n × X n)} (hK : IsCompact K) (hKU : K ⊆ actualMetricLayerBase O)
    (hK₀ : IsClosed K₀) (hK₀U : K₀ ⊆ actualMetricLayerBase O)
    (a : X n × X n → ℂ) (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase O))
    (ha0 : ∀ q∉K₀,a q=0)
    {J : Set ((X n × X n) × ℝ)} (hJ : IsCompact J)
    (hJK : ∀ q∈J,q.1∈K)
    (hJseg : ∀ q∈J,∀ s∈Icc (0 : ℝ) 1,signedLayerCoordinates (q.1.2,s*q.2) ∈ O)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) {d : ℝ} (hd : 0 < d)
    (hzero : ∀ q∈actualMetricLayerDomain O,q.2<d →
      deriv η q.2=0 ∧ deriv (deriv η) q.2=0)
    (M N : ℕ) :
    let B := actualMetricParametricLayerCoefficients hO g hg
    let w (h : ℝ) := B.finiteWave a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) M h
    let A' := fun q : (X n × X n) × ℝ => Matrix.of
      (fun i j : Fin n => (((g (signedLayerCoordinates (q.1.2,q.2)))⁻¹ i.succ j.succ : ℝ) : ℂ))
    let τ' := fun q : (X n × X n) × ℝ =>
      ((-2*laplaceFirstCoeff g (signedLayerCoordinates (q.1.2,q.2)) 0 : ℝ) : ℂ)
    let b' := fun q : (X n × X n) × ℝ => fun i : Fin n =>
      (laplaceFirstCoeff g (signedLayerCoordinates (q.1.2,q.2)) i.succ : ℂ)
    SmoothCollarContribution J (fun h => jointSplitOperator A' τ' b' (w h))
      N (fun h => h^(M+1)*h⁻¹^(2*N+2)) := by
  let T := fun q : (X n × X n) × ℝ => signedLayerCoordinates (q.1.2,q.2)
  have hT : ContDiff ℝ ∞ T :=
    signedLayerCoordinates.contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hTO : MapsTo T (actualMetricLayerDomain O) O := fun _ h => h
  have hFace : MapsTo (fun p : X n × X n => (p,(0 : ℝ)))
      (actualMetricLayerBase O) (actualMetricLayerDomain O) := fun _ h => h.2
  let A := fun q : (X n × X n) × ℝ =>
    ((g (T q))⁻¹).submatrix Fin.succ Fin.succ
  have hA : ∀ i j, ContDiffOn ℝ ∞ (fun q => A q i j) (actualMetricLayerDomain O) :=
    fun i j => (contDiffOn_metric_inv_entry hg i.succ j.succ).comp hT.contDiffOn hTO
  have hSym : ∀ q∈actualMetricLayerDomain O,∀ i j,A q i j=A q j i := by
    intro q hq i j
    exact (congrFun (congrFun (hg.2 (T q) hq).inv.isHermitian.isSymm i.succ) j.succ).symm
  have hPos : ∀ q∈actualMetricLayerBase O,(A (q,0)).PosDef := by
    intro q hq
    exact (hg.2 (T (q,0)) hq.2).inv.submatrix (Fin.succ_injective n)
  let τ := fun q : (X n × X n) × ℝ => (-2)*laplaceFirstCoeff g (T q) 0
  have hτ : ContDiffOn ℝ ∞ τ (actualMetricLayerDomain O) :=
    contDiffOn_const.mul
      ((contDiffOn_laplaceFirstCoeff hO hg 0).comp hT.contDiffOn hTO)
  let b := fun q : (X n × X n) × ℝ => fun i : Fin n =>
    laplaceFirstCoeff g (T q) i.succ
  have hb : ∀ i, ContDiffOn ℝ ∞ (fun q => b q i) (actualMetricLayerDomain O) :=
    fun i => (contDiffOn_laplaceFirstCoeff hO hg i.succ).comp hT.contDiffOn hTO
  exact splitOperatorLayerCoefficients_residual_envelope
    (actualMetricLayerDomain_open hO) (actualMetricLayerBase_open hO)
    hFace A hA hSym hPos τ hτ b hb (fun ν : X n => ν) contDiff_id
    (fun q hq => hq.1) hK hKU hK₀ hK₀U a ha ha0 hJ hJK hJseg η hη hd hzero M N

theorem actualMetricParametricLayerCoefficients_arbitrary_residual_order
    {O : Set (X (n+1))} (hO : IsOpen O)
    (g : MetricField (n+1)) (hg : SmoothMetric O g)
    {K K₀ : Set (X n × X n)} (hK : IsCompact K) (hKU : K ⊆ actualMetricLayerBase O)
    (hK₀ : IsClosed K₀) (hK₀U : K₀ ⊆ actualMetricLayerBase O)
    (a : X n × X n → ℂ) (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase O))
    (ha0 : ∀ q∉K₀,a q=0)
    {J : Set ((X n × X n) × ℝ)} (hJ : IsCompact J)
    (hJK : ∀ q∈J,q.1∈K)
    (hJseg : ∀ q∈J,∀ s∈Icc (0 : ℝ) 1,signedLayerCoordinates (q.1.2,s*q.2) ∈ O)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) {d : ℝ} (hd : 0 < d)
    (hzero : ∀ q∈actualMetricLayerDomain O,q.2<d →
      deriv η q.2=0 ∧ deriv (deriv η) q.2=0)
    (R N : ℕ) :
    let B := actualMetricParametricLayerCoefficients hO g hg
    let w (h : ℝ) := B.finiteWave a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) (R+2*N+1) h
    let A' := fun q : (X n × X n) × ℝ => Matrix.of
      (fun i j : Fin n => (((g (signedLayerCoordinates (q.1.2,q.2)))⁻¹ i.succ j.succ : ℝ) : ℂ))
    let τ' := fun q : (X n × X n) × ℝ =>
      ((-2*laplaceFirstCoeff g (signedLayerCoordinates (q.1.2,q.2)) 0 : ℝ) : ℂ)
    let b' := fun q : (X n × X n) × ℝ => fun i : Fin n =>
      (laplaceFirstCoeff g (signedLayerCoordinates (q.1.2,q.2)) i.succ : ℂ)
    SmoothCollarContribution J (fun h => jointSplitOperator A' τ' b' (w h))
      N (fun h => h^R) := by
  have H := actualMetricParametricLayerCoefficients_residual_envelope
    hO g hg hK hKU hK₀ hK₀U a ha ha0 hJ hJK hJseg η hη hd hzero (R+2*N+1) N
  apply H.mono_weight
  intro h hh _
  have he : R+2*N+1+1=R+(2*N+2) := by omega
  have heq : h^(R+2*N+1+1)*h⁻¹^(2*N+2)=h^R := by
    rw [he,pow_add,inv_pow]
    calc
      h^R*h^(2*N+2)*(h^(2*N+2))⁻¹ =
          h^R*(h^(2*N+2)*(h^(2*N+2))⁻¹) := by ring
      _ = h^R := by rw [mul_inv_cancel₀ (pow_ne_zero _ hh.ne'),mul_one]
  exact le_of_eq heq

end WeightedCalderon.DistributionRegularity
