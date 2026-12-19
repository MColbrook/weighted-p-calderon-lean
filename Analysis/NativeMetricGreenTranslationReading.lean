module
public import NativeTranslationVolume
public import NativeProductDomainRestriction
/-! Actual off-diagonal density transport for the same translated native
product distribution. Both volume factors and every off-diagonal test are
retained. No column integrability or transport premise is supplied.
Codex AI; adapts the attributed NativeMetricGreenDilationReading proof. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeTranslatedGreen (G : E × E → ℝ) (a : E) (z : E × E) : ℝ := G (z+(a,a))

def nativeOffDiagonalTranslationTestCLM (S : Opens E) (a : E) :
    𝓓(nativeOffDiagonalDomain (nativeTranslatedDomain S a),ℝ) →L[ℝ]
      𝓓(nativeOffDiagonalDomain S,ℝ) :=
  nativeTranslationPullbackCLM
    (nativeOffDiagonalDomain (nativeTranslatedDomain S a)) (nativeOffDiagonalDomain S)
    (-a,-a) (by
      intro z hz
      change (z.1 + -a)+a ∈ (S : Set E) ∧
        (z.2 + -a)+a ∈ (S : Set E) ∧ z.1 + -a ≠ z.2 + -a at hz
      change z.1 ∈ (S : Set E) ∧ z.2 ∈ (S : Set E) ∧ z.1 ≠ z.2
      refine ⟨?_,?_,fun he => hz.2.2 (congrArg (fun x : E => x + -a) he)⟩
      · simpa only [neg_add_cancel_right] using hz.1
      · simpa only [neg_add_cancel_right] using hz.2.1)

theorem native_product_translation_offDiagonal_inclusion
    (S : Opens E) (a : E)
    (Ψ : 𝓓(nativeOffDiagonalDomain (nativeTranslatedDomain S a),ℝ)) :
    nativeProductTranslationTestCLM S a
      ((TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain (nativeTranslatedDomain S a),ℝ) →L[ℝ]
          𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) Ψ) =
      (TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ)) (nativeOffDiagonalTranslationTestCLM S a Ψ) := by
  ext z
  rw [nativeProductTranslationTestCLM_apply,
    native_test_inclusion_apply (nativeOffDiagonalDomain_le (nativeTranslatedDomain S a)),
    native_test_inclusion_apply (nativeOffDiagonalDomain_le S)]
  rfl

theorem native_translated_green_offDiagonal_smooth
    (S : Opens E) (a : E) (G : E × E → ℝ)
    (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E))) :
    ContDiffOn ℝ ∞ (nativeTranslatedGreen G a) (OffDiagonal (nativeTranslatedDomain S a : Set E)) := by
  have hMap : MapsTo (fun z : E × E => z+(a,a))
      (OffDiagonal (nativeTranslatedDomain S a : Set E)) (OffDiagonal (S : Set E)) := by
    intro z hz
    refine ⟨hz.1,hz.2.1,fun he => hz.2.2 ?_⟩
    change z.1+a=z.2+a at he
    exact add_right_cancel he
  exact hG.comp (contDiff_id.add contDiff_const).contDiffOn hMap

theorem native_translated_metric_green_offDiagonal_reading
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ)) (G : E × E → ℝ)
    (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (a : E) :
    (nativeTranslatedProductDistribution S T a).comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain (nativeTranslatedDomain S a),ℝ) →L[ℝ]
          𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain (nativeTranslatedDomain S a))
        (fun z : E × E => chartVolume (nativeTranslatedMetric g a) z.1 *
          nativeTranslatedGreen G a z * chartVolume (nativeTranslatedMetric g a) z.2)
        (volume.restrict (nativeOffDiagonalDomain (nativeTranslatedDomain S a) : Set (E × E))) ⊤ := by
  let F : E × E → ℝ := fun z => chartVolume g z.1*G z*chartVolume g z.2
  let Ft : E × E → ℝ := fun z => chartVolume (nativeTranslatedMetric g a) z.1 *
    nativeTranslatedGreen G a z * chartVolume (nativeTranslatedMetric g a) z.2
  have hρ := contDiffOn_metric_volume hg
  have hF : ContDiffOn ℝ ∞ F (OffDiagonal (S : Set E)) :=
    ((hρ.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).mul hG).mul
      (hρ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2.1))
  have hρt := contDiffOn_metric_volume (smoothMetric_nativeTranslated hg a)
  have hFt : ContDiffOn ℝ ∞ Ft (OffDiagonal (nativeTranslatedDomain S a : Set E)) :=
    ((hρt.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).mul
      (native_translated_green_offDiagonal_smooth S a G hG)).mul
        (hρt.comp contDiff_snd.contDiffOn (fun _ hz => hz.2.1))
  have hLI : LocallyIntegrableOn F (nativeOffDiagonalDomain S : Set (E × E))
      (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) :=
    hF.continuousOn.locallyIntegrableOn (nativeOffDiagonalDomain S).isOpen.measurableSet
  have hLIt : LocallyIntegrableOn Ft
      (nativeOffDiagonalDomain (nativeTranslatedDomain S a) : Set (E × E))
      (volume.restrict (nativeOffDiagonalDomain (nativeTranslatedDomain S a) : Set (E × E))) :=
    hFt.continuousOn.locallyIntegrableOn
      (nativeOffDiagonalDomain (nativeTranslatedDomain S a)).isOpen.measurableSet
  ext Ψ
  let phi := nativeOffDiagonalTranslationTestCLM S a Ψ
  have ha : T ((TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ)) phi) =
      ∫ z in (nativeOffDiagonalDomain S : Set (E × E)),phi z*F z := by
    change (T.comp (TestFunction.monoCLM ℝ)) phi = _
    rw [hToff,Distribution.ofFun_apply hLI]
    rfl
  change nativeTranslatedProductDistribution S T a ((TestFunction.monoCLM ℝ) Ψ) = _
  rw [nativeTranslatedProductDistribution_apply,native_product_translation_offDiagonal_inclusion,
    ha,Distribution.ofFun_apply hLIt]
  change (∫ z in (nativeOffDiagonalDomain S : Set (E × E)),Ψ (z.1-a,z.2-a)*F z) =
    ∫ z in (nativeOffDiagonalDomain (nativeTranslatedDomain S a) : Set (E × E)),Ψ z*Ft z
  have hJ := native_offDiagonal_translation_integral S a
    (fun z : E × E => Ψ (z.1-a,z.2-a)*F z)
  simpa only [Prod.fst_add,Prod.snd_add,add_sub_cancel_right,Prod.mk.eta,
    F,Ft,nativeTranslatedMetric,nativeTranslatedGreen,chartVolume] using hJ.symm

end WeightedCalderon.DistributionRegularity
end
