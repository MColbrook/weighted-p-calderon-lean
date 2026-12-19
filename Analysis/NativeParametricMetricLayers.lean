module
public import Proof.Manuscript.MovingTrace.SplitOperatorLayerCoefficients
public import Proof.CalderonPatch.NativeBoundaryLayerCoefficients

/-! Actual all-order parametric boundary-layer data from the genuine local
signed metric, with frequency as a true smooth nonzero parameter. Every
coefficient is an actual normal Taylor derivative of the inverse metric or
the actual native Laplacian drift. No desired transport/symbol data are input.
The checked pinned triangular transport factory is reused with attribution:
OpenAICalderon 606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause,
Copyright 2026 Catalin I. Carstea and Lauri Oksanen, including upstream notices.
Codex AI. The true normal block and source chart are
used in the later physical split/trial application, not silently inferred here. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def actualMetricLayerBase (O : Set (X (n+1))) : Set (X n × X n) :=
  ({0}ᶜ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0 : ℝ)) ∈ O}

def actualMetricLayerDomain (O : Set (X (n+1))) : Set ((X n × X n) × ℝ) :=
  {q | signedLayerCoordinates (q.1.2,q.2) ∈ O}

theorem actualMetricLayerBase_open
    {O : Set (X (n+1))} (hO : IsOpen O) : IsOpen (actualMetricLayerBase O) :=
  isOpen_compl_singleton.prod
    (hO.preimage (signedLayerCoordinates.continuous.comp
      (continuous_id.prodMk continuous_const)))

theorem actualMetricLayerDomain_open
    {O : Set (X (n+1))} (hO : IsOpen O) : IsOpen (actualMetricLayerDomain O) :=
  hO.preimage (signedLayerCoordinates.continuous.comp
    ((continuous_fst.snd).prodMk continuous_snd))

def actualMetricParametricLayerCoefficients
    {O : Set (X (n+1))} (hO : IsOpen O)
    (g : MetricField (n+1)) (hg : SmoothMetric O g) :
    ParametricLayerCoefficients (n := n) (actualMetricLayerBase O) := by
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
  exact splitOperatorLayerCoefficients (actualMetricLayerDomain_open hO)
    hFace A hA hSym hPos τ hτ b hb (fun ν : X n => ν) contDiff_id
      (fun q hq => hq.1)

theorem actualMetricParametricLayerCoefficients_principal
    {O : Set (X (n+1))} (hO : IsOpen O)
    (g : MetricField (n+1)) (hg : SmoothMetric O g) (q : X n × X n) :
    (actualMetricParametricLayerCoefficients hO g hg).kappa q =
      Real.sqrt (faceInverseQuadratic g (fun i => q.1 i) q.2) := rfl

end WeightedCalderon.DistributionRegularity
