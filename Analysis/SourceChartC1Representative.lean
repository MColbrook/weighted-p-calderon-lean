module

public import ChartScalarSourceValueIdentity
public import NativeC1WeakGradientAgreement

/-! A genuine physical C1 representative pulls back to the SAME actual chart
Sobolev base and every genuine first field on a true open cutoff-one core.
Actual inverse-chart QMP supplies the AE scalar identity; classical/native
weak uniqueness, not an assumed chart-gradient identity, supplies derivatives.
The projection and chart inverse remain nonlinear maps. Codex AI
Codex AI; reuses the attributed actual source/QMP proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem actual_native_chart_C1_representative_and_first_fields_on_core {n : ℕ}
    [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn)
    (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hξ : tsupport ξ.toFun ⊆ (A.chart a).target)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKt : K ⊆ (A.chart a).target)
    (hξK : ∀ y ∈ K, ξ.toFun y = 1) (hηK : ∀ y ∈ K, η.toFun y = 1)
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : lowerOrderCLM (by omega : 1≤2) W =
      (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
        (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
        (A.chart_mem_iff_upper a) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn n Ω) :
          WkpSpaceOn n 1 2 (HalfSpace.upper n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiffOn ℝ 1 v Ω)
    (hva : v =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM U)
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (hOU : O ⊆ HalfSpace.upper n) (hOK : O ⊆ K) :
    let H := nativeChartDatumH2 (A.chart a) hEi f0 hf0 η
    let vc := fun y => v ((A.chart a).symm y)
    ContDiffOn ℝ 1 vc O ∧
    vc =ᵐ[domainMeasure n O] wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) ∧
    gradient vc =ᵐ[domainMeasure n O] wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) ∧
    ∀ i : Fin n, PDE.partialDeriv i vc =ᵐ[domainMeasure n O]
      wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) := by
  intro H vc
  have hMap : MapsTo (fun y => (A.chart a).symm y) O Ω := by
    intro y hy
    have hyT := hKt (hOK hy)
    apply ((A.chart_mem_iff_upper a) _ ((A.chart a).map_target hyT)).mpr
    simpa only [(A.chart a).right_inv hyT] using hOU hy
  have hvc : ContDiffOn ℝ 1 vc O :=
    hv.comp (hEi.of_le (by simp)).contDiffOn hMap
  have hInv := actual_inverse_chart_source_predicate_ae A a _ hva
  have hBase := actual_native_chart_affine_scalar_base_ae_on_core A a hEi f0 hf0
    U G hG htrace ξ η hξ K hKt hξK hηK W hW
  have hAE : vc =ᵐ[domainMeasure n O]
      wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) := by
    filter_upwards [hInv.filter_mono (ae_mono (domainMeasure_le hOU)),
      hBase.filter_mono (ae_mono (domainMeasure_le hOU)),
      ae_restrict_mem hO.measurableSet] with y hi hb hy
    exact (hi (hKt (hOK hy))).trans (hb (hOK hy)).symm
  have hGradient := native_C1_base_representative_gradient_ae_on_subdomain hO hOU
    (lowerOrderCLM (by omega : 1≤2) (W+H)) vc hvc hAE
  refine ⟨hvc,hAE,hGradient,?_⟩
  intro i
  rw [native_first_field_base_eq_lower_coordinate]
  filter_upwards [hGradient,
    (wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1≤2) (W+H))).filter_mono
      (ae_mono (domainMeasure_le hOU))] with y hg hn
  exact (PDE.gradient_apply_eq_partialDeriv vc y i).symm.trans
    ((congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hg).trans (hn i))

end WeightedCalderon.CriticalRegularity
