module
public import DensityNormalizeWeightedReading
public import NativeMetricGreenColumnReading
public import LocalSmoothMatrixTests
import Mathlib.Tactic

/-! Euclidean normalization of the SAME actual native point distribution.
The exact reciprocal-density LF multiplier converts its metric point law;
the punctured reading becomes literal G dx. No across-pole L1 is inferred.
The actual full product law and symmetry are retained as original Green data.
New assembly: Codex AI; prior attributed canonical source
evaluation, density, and native distribution foundations are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeMetricGreenPointEuclidean
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (q : E) (hq : q ∈ (S : Set E)) : 𝓓'(S,ℝ) :=
  densityNormalizeDistribution hn S (chartVolume g) (contDiffOn_metric_volume hg)
    (metricDensity_nonzero S g hg)
    (nativeMetricGreenPointDistribution hn S g hg T hT q hq)

theorem nativeMetricGreenPointEuclidean_matrix_action
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),T psi = T (nativeProductTestSwap S S psi))
    (q : E) (hq : q ∈ (S : Set E)) (phi : 𝓓(S,ℝ)) :
    nativeMetricGreenPointEuclidean hn S g hg T hT q hq
      (localMatrixTestOperator S (fun i j x => divergenceCoeff g x i j)
        (contDiffOn_divergenceCoeff hg)
        (fun i j x hx => divergenceCoeff_symm hg hx i j) phi) = phi q := by
  change densityNormalizeDistribution hn S (chartVolume g) (contDiffOn_metric_volume hg)
    (metricDensity_nonzero S g hg)
    (nativeMetricGreenPointDistribution hn S g hg T hT q hq) _ = phi q
  rw [densityNormalized_metric_negative_action]
  exact nativeMetricGreenPointDistribution_negative_test hn S g hg T hT hSym q hq phi

theorem nativeMetricGreenPointEuclidean_restricted_matrix_action
    (hn : 0 < n) (S Ω : Opens E) (hΩS : Ω ≤ S) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),T psi = T (nativeProductTestSwap S S psi))
    (q : E) (hq : q ∈ (S : Set E))
    (b : Fin n → Fin n → E → ℝ) (hb : ∀ i j,ContDiff ℝ ∞ (b i j))
    (hGerm : ∀ x ∈ (Ω : Set E),∀ i j,
      b i j =ᶠ[nhds x] fun y => divergenceCoeff g y i j)
    (phi : 𝓓(Ω,ℝ)) :
    ((nativeMetricGreenPointEuclidean hn S g hg T hT q hq).comp
      (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ)))
      (matrixTestOperator b hb Ω phi) = phi q := by
  change nativeMetricGreenPointEuclidean hn S g hg T hT q hq
    (TestFunction.monoCLM ℝ (matrixTestOperator b hb Ω phi)) = phi q
  rw [← enlargeNativeTest_eq_monoCLM hΩS,
    ← localMatrixTestOperator_extension S Ω hΩS
      (fun i j x => divergenceCoeff g x i j) b (contDiffOn_divergenceCoeff hg)
      (fun i j x hx => divergenceCoeff_symm hg hx i j) hb hGerm phi]
  exact nativeMetricGreenPointEuclidean_matrix_action
    hn S g hg T hT hSym q hq (enlargeNativeTest hΩS phi)

theorem nativeMetricGreenPointEuclidean_punctured_reading
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),T psi = T (nativeProductTestSwap S S psi))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E × E => chartVolume g p.1 * G p * chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (q : E) (hq : q ∈ (S : Set E)) :
    let O : Opens E := ⟨(S : Set E) \ {q},S.isOpen.sdiff isClosed_singleton⟩
    (nativeMetricGreenPointEuclidean hn S g hg T hT q hq).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun O (fun x => G (x,q))
        (volume.restrict (O : Set E)) ⊤ := by
  dsimp only
  let O : Opens E := ⟨(S : Set E) \ {q},S.isOpen.sdiff isClosed_singleton⟩
  have hOS : O ≤ S := sdiff_subset
  let U := nativeMetricGreenPointDistribution hn S g hg T hT q hq
  have hColumn : U.comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun O (fun x => G (x,q) * chartVolume g x)
        (volume.restrict (O : Set E)) ⊤ :=
    nativeMetricGreenPointDistribution_punctured_reading hn S g hg T hT hSym G hG hToff q hq
  have hRestrict := densityNormalizeDistribution_restrict hn O S hOS (chartVolume g)
    (contDiffOn_metric_volume hg) (metricDensity_nonzero S g hg) U
  have hGq : ContDiffOn ℝ ∞ (fun x => G (x,q)) (O : Set E) :=
    hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hx.1,hq,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)
  change (densityNormalizeDistribution hn S (chartVolume g) (contDiffOn_metric_volume hg)
    (metricDensity_nonzero S g hg) U).comp _ = _
  rw [hRestrict,hColumn]
  have hComm : (fun x => G (x,q) * chartVolume g x) =
      (fun x => chartVolume g x * G (x,q)) := funext fun _ => mul_comm _ _
  rw [hComm]
  exact densityNormalizeDistribution_ofFun_weighted hn O (chartVolume g)
    ((contDiffOn_metric_volume hg).mono hOS)
    (fun x hx => metricDensity_nonzero S g hg x (hOS hx)) _ hGq

end WeightedCalderon.DistributionRegularity
