module
public import NativeParametricMetricLayers
/-! Genuine transport layers for an arbitrary smooth real normal drift.
The tangential principal matrix is the actual inverse of a positive smooth
normal metric; the normal and tangent first-order coefficients are actual
given smooth scalar fields, not required to be Levi-Civita drifts. This
dimension-free constructor is used with the computed pullback conductivity
drift, including dimension two. It constructs all triangular profile data
using the pinned splitOperatorLayerCoefficients proof (OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause, Carstea/Oksanen).
Codex AI; original notices and genuine coordinate calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def actualNormalDriftParametricLayerCoefficients
    {O : Set (X (n+1))} (hO : IsOpen O)
    (g : MetricField (n+1)) (hg : SmoothMetric O g)
    (d : X (n+1) → Fin (n+1) → ℝ)
    (hd : ∀ i,ContDiffOn ℝ ∞ (fun x => d x i) O) :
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
  let τ := fun q : (X n × X n) × ℝ => (-2)*d (T q) 0
  have hτ : ContDiffOn ℝ ∞ τ (actualMetricLayerDomain O) :=
    contDiffOn_const.mul
      ((hd 0).comp hT.contDiffOn hTO)
  let b := fun q : (X n × X n) × ℝ => fun i : Fin n =>
    d (T q) i.succ
  have hb : ∀ i, ContDiffOn ℝ ∞ (fun q => b q i) (actualMetricLayerDomain O) :=
    fun i => (hd i.succ).comp hT.contDiffOn hTO
  exact splitOperatorLayerCoefficients (actualMetricLayerDomain_open hO)
    hFace A hA hSym hPos τ hτ b hb (fun ν : X n => ν) contDiff_id
      (fun q hq => hq.1)

theorem actualNormalDriftParametricLayerCoefficients_principal
    {O : Set (X (n+1))} (hO : IsOpen O)
    (g : MetricField (n+1)) (hg : SmoothMetric O g)
    (d : X (n+1) → Fin (n+1) → ℝ)
    (hd : ∀ i,ContDiffOn ℝ ∞ (fun x => d x i) O) (q : X n × X n) :
    (actualNormalDriftParametricLayerCoefficients hO g hg d hd).kappa q =
      Real.sqrt (faceInverseQuadratic g (fun i => q.1 i) q.2) := rfl

end WeightedCalderon.DistributionRegularity
