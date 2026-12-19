module

public import SourceJointPiola
public import JointNormalCoreSystem
public import ChartDatumHessianCap

/-! Genuine source state constructs the ENTIRE full-normal chart system.
One actual datum-gradient and Hessian cap is chosen BEFORE every cap and
unknown. Actual source H2, inverse-gradient matching and the SAME full
normal reference discharge both state ranges. Every joint H1 flux,
coefficient and geometry-load row is constructed. Genuine source Piola
then identifies its own negative-divergence load as zero on the WHOLE
cutoff-one core. The transparent output conjunction contains literal
maps/weak rows/equations only, and is PROVED rather than supplied.
The displayed physical gradient cap is an already proved source-family
input, not a modulus or unknown derivative certificate.
Regularization-uniform active annulus and oscillation remain separate.
Reuse attributed actual affine H2/datum, joint chain, compact geometry
and original weak Piola proofs. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false

def NativeFullNormalSystemOn {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (m+1))))
    (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (C : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))) : Prop :=
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  let Y := nativeWindowCoordinates D θ
  let P := nativeH1GradientField D (W+H)
  let R := nativeH1NormalReferenceField D W H (Fin.last m)
  ContDiff ℝ 1 J ∧ HasCompactSupport J ∧ LipschitzWith C J ∧ J 0=0 ∧
  NativeJointFluxPairRows J Y P R Q S ∧
  (∀ i j,‖A i j‖≤C ∧ ‖B i j‖≤C) ∧
  (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
    (∀ i,wkpBaseCoordinateCLM (Q i) x=cappedUnshiftedChartFlux E p ε L b
      (x,P.val (baseIndex (m+1) 1) x) i) ∧
    (∀ i,wkpBaseCoordinateCLM (S i) x=cappedUnshiftedChartFlux E p ε L b
      (x,R.val (baseIndex (m+1) 1) x) i) ∧
    (∀ i j,A i j x=(cappedChartStateTensor E p ε L b x
      (P.val (baseIndex (m+1) 1) x) (EuclideanSpace.single j 1)) i) ∧
    (∀ i j,B i j x=(cappedChartStateTensor E p ε L b x
      (R.val (baseIndex (m+1) 1) x) (EuclideanSpace.single j 1)) i) ∧
    (∀ i l,GQ i l x=fderiv ℝ (cappedUnshiftedChartFlux E p ε L b)
      (x,P.val (baseIndex (m+1) 1) x) (EuclideanSpace.single l 1,0) i) ∧
    (∀ i l,GS i l x=fderiv ℝ (cappedUnshiftedChartFlux E p ε L b)
      (x,R.val (baseIndex (m+1) 1) x) (EuclideanSpace.single l 1,0) i)) ∧
  ∀ v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
    nativeMatrixBilinear (nativeNormalSkewCoefficient A B (Fin.last m))
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM (Fin.last m) (W+H)))
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v)=
        -(∑ i,⟪nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i,
          wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ)

theorem exists_actual_weighted_source_full_normal_system {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A0.N) (hE : ContDiff ℝ 2 (fun x => A0.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart a).symm y))
    (p : ℝ) (hp : 1 < p) (b f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hf0 : ContDiff ℝ ∞ f0)
    (N : ℝ) (hN : 0≤N)
    (ξ η χ θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun ⊆ (A0.chart a).target)
    (hξbound : ∀ y ∈ HalfSpace.upper (m+1),|ξ.toFun y|≤1)
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ (A0.chart a).target) (hV : IsOpen V) (hKV : K ⊆ V)
    (hχK : tsupport χ.toFun ⊆ K)
    (hξcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (hηcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1)
    (hθcore : EqOn (fun y => θ y) (fun _ => 1) V) :
    let H := nativeChartDatumH2 (A0.chart a) hEi f0 hf0 η
    ∃ D0 H0 : ℝ,0 < D0 ∧ 0 < H0 ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) H) x‖≤D0) ∧
      (∀ k l j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),|nativeTangentDatumRow H k l j x|≤H0) ∧
      ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      ((wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) Ω] f0) →
      ∀ (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω)),
      (∀ v : H10SpaceOn (m+1) Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure (m+1) Ω)=0) →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤N) →
      ∃ (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
        (C : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn ∧
      lowerOrderCLM (by omega : 1≤2) W=
        (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
          (A0.chart_contDiff a) (A0.chart_symm_contDiff a) (A0.chart_target_bounded a)
          (A0.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
      NativeFullNormalSystemOn (A0.chart a) p ε L b K θ W H J C Q S A B GQ GS ∧
      (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ y=1 → nativeFluxOwnLoad Q y=0) := by
  intro H
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  obtain ⟨D0,hD0,hHcap⟩ := exists_actual_native_chart_datum_gradient_cap (A0.chart a) hEi f0 hf0 η
  obtain ⟨H0,hH0,hHess⟩ := exists_actual_chart_tangent_datum_cap (A0.chart a) hEi f0 hf0 η
  refine ⟨D0,H0,hD0,hH0,hHcap,hHess,?_⟩
  intro ε L hε hL U G hG htrace hweak hcap
  obtain ⟨W,hWtrace,hWbase,_hWtan⟩ := exists_weighted_capped_shifted_chart_H2 A0 hΩb a hE
    (hEi.of_le (by simp)) ξ hξtarget hξbound p ε L hp hε hL b hb hbc f0 hf0 G U hG htrace hweak
  have hW := native_affine_chart_H2_lower_eq_actual_pullback A0 a f0 U G hG htrace ξ hξtarget W hWbase
  let P := nativeH1GradientField D (W+H)
  obtain ⟨B0,hB0,hgeom⟩ := exists_actual_compact_chart_gradient_range (A0.chart a)
    (A0.chart_contDiff a) (A0.chart_symm_contDiff a) K hK hKt
  have hPcap := actual_chart_full_gradient_range_of_physical_cap A0 hΩb a hEi f0 hf0 U G hG htrace
    ξ η hξtarget K hKt hξcore hηcore B0 N hB0.le hgeom hcap W hW
  obtain ⟨J,C,Q,S,A,B,GQ,GS,hJ,hJcompact,hLip,hJ0,hrows,hABcap,htrue,hLaw⟩ :=
    exists_actual_joint_normal_core_system (A0.chart a) hE (hEi.of_le (by simp)) K V hK hKt hV hKV
      θ hθcore p ε L hε hL b hb W H hWtrace (B0*N) D0 (mul_nonneg hB0.le hN) hD0.le hPcap hHcap
  have hQtrue : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y ∈ K →∀ i,
      wkpBaseCoordinateCLM (Q i) y=cappedUnshiftedChartFlux (A0.chart a) p ε L b
        (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y) i := by
    filter_upwards [htrue,nativeH1GradientField_base_ae D (W+H)] with y ht hpv hy i
    have hh := (ht hy).1 i
    change P.val (baseIndex (m+1) 1) y=wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y at hpv
    rw [hpv] at hh
    exact hh
  obtain ⟨q,_hq,hqweak,hPiola⟩ := exists_actual_weighted_chart_full_flux_matching A0 hΩb a hEi
    p ε L hp hε hL b f0 hb hbc hf0 U G hG htrace (fun v => (hweak v).2)
    ξ η hξtarget K hKt hξcore hηcore
  have hQpiola : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y ∈ tsupport χ.toFun →∀ i,
      wkpBaseCoordinateCLM (Q i) y=
        (piolaTransform (A0.chart a) (fun x => WithLp.toLp 2 (fun j => q j x)) y) i := by
    filter_upwards [hQtrue,hPiola W hW] with y ht hpv hy i
    exact (ht (hχK hy) i).trans (congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i) (hpv (hχK hy)))
  have hload := actual_H1_Piola_flux_own_load_zero_on_core A0 a q hqweak χ (hχK.trans hKt) Q hQpiola
  refine ⟨W,J,C,Q,S,A,B,GQ,GS,hWtrace,hW,?_,hload⟩
  exact ⟨hJ,hJcompact,hLip,hJ0,hrows,hABcap,htrue,hLaw⟩

end WeightedCalderon.CriticalRegularity
