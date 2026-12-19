module
public import ActualLocalShiftedChartH2
public import ShiftedNativePairing
public import ActualLocalNativeSmoothDatumShift
public import ApproximationCalculus

/-! Genuine chart H2 with constructed affine zero-trace state, actual translated source and true local equation, all retained for further boundary bootstrap. This exposes the native chart graph from the independently reviewed physical H2 assembly. No H2 or boundary derivative trace certificate is supplied. PDEAtlas Team Apache-2.0 and project actual datum/Piola proofs reused with attribution; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set TopologicalSpace Filter
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_local_native_chart_H2_of_smooth_Dirichlet_data
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin hΩ.N) (hE : ContDiff ℝ 2 (fun x => hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y => (hΩ.chart a).symm y))
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hηbound : ∀ y ∈ HalfSpace.upper n, |η.toFun y| ≤ 1)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hJ : ContDiff ℝ 1 J)
    (C L : ℝ≥0) (hC : LipschitzWith C J) (hL : LipschitzWith L (fderiv ℝ J))
    (m : ℝ) (hm : 0 < m) (hmono : ∀ z w,m*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ (⊤ : ℕ∞) f0)
    (G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f0)
    (U : WkpSpaceOn n 1 2 Ω)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (f : DerivLp n 2 Ω)
    (hweak : ∀ w : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω, x ∉ (hΩ.chart a).source → baseCoordCLM w x = 0) →
      Integrable (fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
        (domainMeasure n Ω) ∧
      (∫ x,⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
        ∫ x,f x*wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω) :
    ∃ (V : Wkp0SpaceOn n 1 2 Ω) (F : DerivLp n 2 Ω)
      (q : Fin n → DerivLp n 2 Ω)
      (W : WkpSpaceOn n 2 2 (HalfSpace.upper n)),
      (V : WkpSpaceOn n 1 2 Ω) = U-G ∧
      ((F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => f x+∑ i : Fin n,fderiv ℝ J (gradient f0 x)
          (gradient (PDE.partialDeriv i f0) x) i) ∧
      (∀ᵐ x ∂domainMeasure n Ω,
        J (WithLp.toLp 2 (fun i => derivCoordCLM i V x)+gradient f0 x)-J (gradient f0 x)=
          WithLp.toLp 2 (fun i => q i x)) ∧
      (∀ w : H10SpaceOn n Ω,
        (∀ᵐ x ∂domainMeasure n Ω,x ∉ (hΩ.chart a).source → baseCoordCLM w x=0) →
        (∑ i,⟪q i,derivCoordCLM i w⟫_ℝ)=⟪F,baseCoordCLM w⟫_ℝ) ∧
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n) ∧
      (W.val (baseIndex n 2) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun y => η.toFun y*baseCoordCLM V ((hΩ.chart a).symm y) := by
  obtain ⟨V,F,hV,hF,hEquation⟩ := exists_actual_local_native_smooth_datum_shifted_equation
    hΩ.isOpen hΩb (hΩ.chart a).source J hJ C hC f0 hf0 G hG U htrace f hweak
  have hgf : ContDiff ℝ 1 (gradient f0) := (Profile.gradient_contDiff f0 hf0).of_le (by simp)
  let q := actualShiftedFluxCoordinate Ω J C hC (gradient f0) hgf.continuous V
  have hq : ∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i V x)+gradient f0 x)-J (gradient f0 x)=
        WithLp.toLp 2 (fun i => q i x) := by
    have hcoords := ae_all_iff.mpr fun i => actualShiftedFluxCoordinate_ae Ω J C hC (gradient f0) hgf.continuous V i
    filter_upwards [Lp.euclideanTuple_apply_ae (fun i => derivCoordCLM i V),hcoords] with x hx hqx
    have hdx : Lp.euclideanTuple (fun i => derivCoordCLM i V) x=WithLp.toLp 2 (fun i => derivCoordCLM i V x) :=
      PiLp.ext fun i => hx i
    rw [← hdx]
    exact PiLp.ext fun i => (hqx i).symm
  have heq : ∀ w : H10SpaceOn n Ω,
      (∀ᵐ x ∂domainMeasure n Ω, x ∉ (hΩ.chart a).source → baseCoordCLM w x = 0) →
      (∑ i,⟪q i,derivCoordCLM i w⟫_ℝ) = ⟪F,baseCoordCLM w⟫_ℝ := by
    intro w hw
    rw [(actualShiftedFluxCoordinate_integrable_pairing Ω J C hC (gradient f0) hgf.continuous V w).2,
      (hEquation w hw).2,L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Real.inner_apply,wkpBaseCoordinateCLM_apply,baseCoordCLM_apply]
  obtain ⟨M,_,hchart⟩ := exists_actual_local_shifted_H2_chartCutoff_of_weakEquation hΩ a hE hSymm
    J (gradient f0) (hJ.differentiable (by simp)) hgf C L hC hL m hm hmono η hη hηbound
  obtain ⟨W,hTraceW,hBaseW,_⟩ := hchart V q F hq heq
  exact ⟨V,F,q,W,hV,hF,hq,heq,hTraceW,hBaseW⟩

end WeightedCalderon.Extension
