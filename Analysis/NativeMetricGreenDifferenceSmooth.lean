module

public import NativeMetricGreenDifferenceSources
public import JointSliceGradient
public import SmoothCompactKernelIntegral
public import Proof.CalderonN.GreenSourceCutoff
public import Proof.CalderonN.MetricCalculus

/-! Genuine joint smoothness of the metric cutoff commutator and its fixed
annular integral, including the inner diagonal. Only local smooth coefficient
and separated actual kernel windows are inputs; no smooth correction, source
inverse, parameter-regularity or Green-comparison certificate is assumed.
Codex AI, adapting Codex AI's attributed
JointSliceGradient and GreenAnnularCorrectionSmooth calculus, with the original
BSD-3-Clause OpenAI Calderon metric commutator and compact integral theorem. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open WeightedCalderon.GreenSource
open scoped ENNReal ContDiff Distributions Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifference_slice_coordDeriv_smooth
    (U V : Set E) (hU : IsOpen U) (hV : IsOpen V)
    (L : E × E → ℝ) (hL : ContDiffOn ℝ ∞ L (U ×ˢ V)) (j : Fin n) :
    ContDiffOn ℝ ∞ (fun z : E × E => coordDeriv j (fun x => L (x,z.2)) z.1)
      (U ×ˢ V) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ L) (U ×ˢ V) :=
    (contDiffOn_infty_iff_fderiv_of_isOpen (hU.prod hV)).mp hL |>.2
  have hc : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ L z).comp (ContinuousLinearMap.inl ℝ E E)) (U ×ˢ V) :=
    hd.clm_comp contDiffOn_const
  have hs := hc.clm_apply (contDiffOn_const (c := axis j))
  apply hs.congr
  intro z hz
  change fderiv ℝ (fun x => L (x,z.2)) z.1 (axis j) =
    ((fderiv ℝ L z).comp (ContinuousLinearMap.inl ℝ E E)) (axis j)
  rw [(firstSlice_hasFDerivAt L z.1 z.2
    ((hL.contDiffAt ((hU.prod hV).mem_nhds hz)).differentiableAt (by simp))).fderiv]

theorem nativeMetricGreenDifference_cutoff_error_joint_smooth
    (U V : Set E) (hU : IsOpen U) (hV : IsOpen V)
    (a : E → Mat n) (ha : ContDiffOn ℝ ∞ a U)
    (χ : E → ℝ) (hχ : ContDiffOn ℝ ∞ χ U)
    (L : E × E → ℝ) (hL : ContDiffOn ℝ ∞ L (U ×ˢ V)) :
    ContDiffOn ℝ ∞
      (fun z : E × E => greenSourceCutoffError a χ (fun x => L (x,z.2)) z.1)
      (U ×ˢ V) := by
  have hA (i j : Fin n) : ContDiffOn ℝ ∞ (fun x => a x i j) U :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).contDiff.comp_contDiffOn ha
  have hχD (i : Fin n) : ContDiffOn ℝ ∞ (coordDeriv i χ) U :=
    contDiffOn_coordDeriv hχ hU i
  have hrow (i : Fin n) : ContDiffOn ℝ ∞
      (fun x => ∑ j : Fin n,a x i j * coordDeriv j χ x) U :=
    ContDiffOn.sum fun j _ => (hA i j).mul (hχD j)
  have hdiv : ContDiffOn ℝ ∞ (negativeBallDivergence a χ) U := by
    exact (ContDiffOn.sum fun i _ => contDiffOn_coordDeriv (hrow i) hU i).neg
  have hdivlift : ContDiffOn ℝ ∞
      (fun z : E × E => negativeBallDivergence a χ z.1) (U ×ˢ V) :=
    hdiv.comp contDiffOn_fst (fun _ hz => hz.1)
  have hAlift (i j : Fin n) : ContDiffOn ℝ ∞ (fun z : E × E => a z.1 i j) (U ×ˢ V) :=
    (hA i j).comp contDiffOn_fst (fun _ hz => hz.1)
  have hχlift (i : Fin n) : ContDiffOn ℝ ∞ (fun z : E × E => coordDeriv i χ z.1)
      (U ×ˢ V) := (hχD i).comp contDiffOn_fst (fun _ hz => hz.1)
  exact (hL.mul hdivlift).sub
    (contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hAlift i j).mul (hχlift i)).mul
        (nativeMetricGreenDifference_slice_coordDeriv_smooth U V hU hV L hL j)))

def nativeMetricGreenDifferenceCorrection
    (a : E → Mat n) (χ : E → ℝ) (G L : E × E → ℝ)
    (K : Set E) (q : E × E) : ℝ :=
  -(∫ z in K,G (q.1,z)*greenSourceCutoffError a χ (fun x => L (x,q.2)) z)

theorem nativeMetricGreenDifferenceCorrection_joint_smooth
    (U X Y K : Set E) (hU : IsOpen U) (hX : IsOpen X) (hY : IsOpen Y)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (a : E → Mat n) (ha : ContDiffOn ℝ ∞ a U)
    (χ : E → ℝ) (hχ : ContDiffOn ℝ ∞ χ U)
    (G L : E × E → ℝ)
    (hG : ContDiffOn ℝ ∞ G (X ×ˢ U))
    (hL : ContDiffOn ℝ ∞ L (U ×ˢ Y)) :
    ContDiffOn ℝ ∞ (nativeMetricGreenDifferenceCorrection a χ G L K) (X ×ˢ Y) := by
  have herr := nativeMetricGreenDifference_cutoff_error_joint_smooth U Y hU hY a ha χ hχ L hL
  have hGlift : ContDiffOn ℝ ∞
      (fun z : E × (E × E) => G (z.2.1,z.1)) (U ×ˢ (X ×ˢ Y)) :=
    hG.comp (contDiff_snd.fst.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨hz.2.1,hz.1⟩)
  have hElift : ContDiffOn ℝ ∞
      (fun z : E × (E × E) => greenSourceCutoffError a χ (fun x => L (x,z.2.2)) z.1)
      (U ×ˢ (X ×ˢ Y)) :=
    herr.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn (fun _ hz => ⟨hz.1,hz.2.2⟩)
  exact (compact_volume_integral_contDiffOn K U (X ×ˢ Y) hK hKU hU (hX.prod hY)
    (fun z q => G (q.1,z)*greenSourceCutoffError a χ (fun x => L (x,q.2)) z)
    (hGlift.mul hElift)).neg

end WeightedCalderon.DistributionRegularity
end
