
module
public import NativeMetricGreenColumnDistribution
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic

/-! The ACTUAL native point distribution is the true density-weighted literal Green COLUMN on the punctured domain. Actual off-source source representation, native-derived symmetry, true test inclusion and compact support prove this equality of native distributions. No column L1 across the pole is inferred. Codex AI; Mathlib Apache-2.0 native distribution/compact integration and own attributed genuine Green/source foundations reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)


theorem nativeMetricGreenPointDistribution_punctured_reading
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (q : E) (hq : q ∈ (S : Set E)) :
    let O : Opens E := ⟨(S : Set E) \ {q},S.isOpen.sdiff isClosed_singleton⟩
    (nativeMetricGreenPointDistribution hn S g hg T hT q hq).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun O (fun y => G (y,q)*chartVolume g y)
        (volume.restrict (O : Set E)) ⊤ := by
  dsimp only
  let O : Opens E := ⟨(S : Set E) \ {q},S.isOpen.sdiff isClosed_singleton⟩
  have hOS : O ≤ S := sdiff_subset
  have hH : ContDiffOn ℝ ∞ (fun y => G (y,q)*chartVolume g y) (O : Set E) :=
    (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun y hy => ⟨hy.1,hq,fun he => hy.2 (mem_singleton_iff.mpr he)⟩)).mul
      ((contDiffOn_metric_volume hg).mono hOS)
  have hloc : LocallyIntegrableOn (fun y => G (y,q)*chartVolume g y) (O : Set E)
      (volume.restrict (O : Set E)) :=
    hH.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  ext φ
  let f : 𝓓(S,ℝ) := TestFunction.monoCLM ℝ φ
  have hfun : (f : E → ℝ) = φ := by
    change ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) φ : E → ℝ) = _
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,hOS⟩]
  have hqf : q ∉ tsupport (f : E → ℝ) := by
    rw [hfun]
    exact fun h => (φ.tsupport_subset h).2 (mem_singleton q)
  have hI := native_metric_kernel_source_integral_off_support S g hg T G hG hToff f _
    (nativeMetricGreenSourcePotential_smooth hn S g hg T hT f)
    (nativeMetricGreenSourcePotential_reading hn S g hg T hT f)
  have hzero (y : E) (hy : y ∉ (O : Set E)) :
      G (q,y)*f y*chartVolume g y = 0 := by
    rw [congrFun hfun y,image_eq_zero_of_notMem_tsupport
      (fun h => hy (φ.tsupport_subset h)),mul_zero,zero_mul]
  change nativeMetricGreenSourcePotential hn S g hg T hT f q = _
  rw [Distribution.ofFun_apply hloc]
  calc
    _ = ∫ y,G (q,y)*f y*chartVolume g y := hI ⟨hq,hqf⟩
    _ = ∫ y in (O : Set E),G (q,y)*f y*chartVolume g y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ y,φ y • (G (y,q)*chartVolume g y) ∂volume.restrict (O : Set E) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
      rw [native_metric_green_offDiagonal_symmetry S g hg T hSym G hG hToff
        q hq y hy.1 (fun he => hy.2 (mem_singleton_iff.mpr he.symm)),congrFun hfun y]
      simp only [smul_eq_mul]
      ring

end WeightedCalderon.DistributionRegularity
end
