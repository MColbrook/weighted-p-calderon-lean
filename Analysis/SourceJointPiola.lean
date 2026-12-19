module

public import SourceChartH2Identity
public import WeightedChartFluxMatching
public import ChartGradientRange
public import JointFluxOwnNormalLaw
public import PiolaOwnLoadCore
public import NativeNormalReferenceFields

/-! Actual original weighted source produces the joint reference flux.
Every H2 graph, joint C1 Lipschitz extension, native nonlinear flux and
reference flux in this theorem is CONSTRUCTED. The actual physical AE
gradient cap selects a finite target-state radius using real compact
inverse geometry. True original weak Piola transport identifies the
constructed negative-divergence load as zero on the whole cutoff core.
Outside that core it remains the genuine constructed L2 divergence load;
no fictitious extended global source equation is asserted. The displayed
physical gradient cap is a previously proved source-family input, not a
boundary modulus or a derivative estimate. Fixed-cap extension constants
are explicitly retained. Reuse attributed actual affine H2, native joint
chain/trace, compact localization and weak Piola proofs. Codex AI
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false

def NativeJointFluxPairRows {m : ℕ}
    (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
      EuclideanSpace ℝ (Fin (m+1)))
    (Y P R : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) : Prop :=
  (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i,
    wkpBaseCoordinateCLM (Q i) x=J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x) i) ∧
  (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i,
    wkpBaseCoordinateCLM (S i) x=J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x) i) ∧
  (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i k,
    wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) x=
      fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x)
        (Y.val (singleDerivIndex (m+1) k) x,P.val (singleDerivIndex (m+1) k) x) i) ∧
  (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i k,
    wkpCoordinateCLM (singleDerivIndex (m+1) k) (S i) x=
      fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x)
        (Y.val (singleDerivIndex (m+1) k) x,R.val (singleDerivIndex (m+1) k) x) i) ∧
  ∀ i : Fin (m+1),Q i-S i ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
    (Ω := HalfSpace.upper (m+1))

theorem native_joint_flux_pair_reference_equation {m : ℕ}
    (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
      EuclideanSpace ℝ (Fin (m+1)))
    (Y P R : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hrows : NativeJointFluxPairRows J Y P R Q S)
    (v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (∑ i,⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i),
      wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ)=
        -⟪nativeFluxOwnLoad Q,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) v⟫_ℝ+
          ∑ i,(⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (S i),
            wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ-
              ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) (S i),
                wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) v⟫_ℝ) := by
  exact native_halfspace_reference_normal_flux_equation_all_H1 Q S (nativeFluxOwnLoad Q)
    (native_flux_own_load_weak_equation Q) (fun i _hi => hrows.2.2.2.2 i) v

theorem exists_actual_weighted_source_joint_Piola_flux {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A.N) (hE : ContDiff ℝ 2 (fun x => A.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn (m+1) 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω))
    (hweak : ∀ v : H10SpaceOn (m+1) Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
        (domainMeasure (m+1) Ω) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure (m+1) Ω)=0)
    (N : ℝ) (hN : 0 ≤ N)
    (hcap : ∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤N)
    (ξ η χ θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun ⊆ (A.chart a).target)
    (hξbound : ∀ y ∈ HalfSpace.upper (m+1),|ξ.toFun y|≤1)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ (A.chart a).target) (hχK : tsupport χ.toFun ⊆ K)
    (hξcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (hηcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1)
    (hθcore : ∀ y ∈ K,θ y=1) :
    ∃ (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
      (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
        EuclideanSpace ℝ (Fin (m+1))) (C : ℝ≥0)
      (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈ wkp0SubmoduleOn ∧
      lowerOrderCLM (by omega : 1 ≤ 2) W=
        (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
          (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
          (A.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
      ContDiff ℝ 1 J ∧ HasCompactSupport J ∧ LipschitzWith C J ∧ J 0=0 ∧
      NativeJointFluxPairRows J
        (nativeWindowCoordinates ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ θ)
        (nativeH1GradientField ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
          (W+nativeChartDatumH2 (A.chart a) hEi f0 hf0 η))
        (nativeH1NormalReferenceField ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
          W (nativeChartDatumH2 (A.chart a) hEi f0 hf0 η) (Fin.last m)) Q S ∧
      (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y ∈ K →∀ i,
        wkpBaseCoordinateCLM (Q i) y=cappedUnshiftedChartFlux (A.chart a) p ε L b
          (y,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2)
            (W+nativeChartDatumH2 (A.chart a) hEi f0 hf0 η)) y) i) ∧
      (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ y=1 → nativeFluxOwnLoad Q y=0) := by
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  obtain ⟨W,hWtrace,hWbase,_hWtan⟩ := exists_weighted_capped_shifted_chart_H2 A hΩb a hE
    (hEi.of_le (by simp)) ξ hξtarget hξbound p ε L hp hε hL b hb hbc f0 hf0 G U hG htrace hweak
  have hW := native_affine_chart_H2_lower_eq_actual_pullback A a f0 U G hG htrace ξ hξtarget W hWbase
  let H := nativeChartDatumH2 (A.chart a) hEi f0 hf0 η
  let P := nativeH1GradientField D (W+H)
  let R := nativeH1NormalReferenceField D W H (Fin.last m)
  let Y := nativeWindowCoordinates D θ
  obtain ⟨B,hB,hgeom⟩ := exists_actual_compact_chart_gradient_range (A.chart a)
    (A.chart_contDiff a) (A.chart_symm_contDiff a) K hK hKt
  have hPcap := actual_chart_full_gradient_range_of_physical_cap A hΩb a hEi f0 hf0 U G hG htrace
    ξ η hξtarget K hKt hξcore hηcore B N hB.le hgeom hcap W hW
  obtain ⟨V,_hV,hKV,_hVE,hBuild⟩ := exists_actual_uniform_capped_chart_flux_localization
    (A.chart a) hE (hEi.of_le (by simp)) K hK hKt
  obtain ⟨J,C,hJ,hJcompact,hLip,hJ0,heq,_hDf⟩ := hBuild p ε L hε hL b hb (B*N+1)
  obtain ⟨Q,S,hQ,hS,hDQ,hDS,hzero,_hweak,_hlaw⟩ :=
    exists_actual_joint_flux_reference_own_normal_law J hJ C hLip hJ0 Y P R
      (native_halfspace_normal_reference_input_difference_mem_H10 W H hWtrace)
  have hrows : NativeJointFluxPairRows J Y P R Q S := ⟨hQ,hS,hDQ,hDS,hzero⟩
  have hQtrue : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y ∈ K →∀ i,
      wkpBaseCoordinateCLM (Q i) y=cappedUnshiftedChartFlux (A.chart a) p ε L b
        (y,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W+H)) y) i := by
    filter_upwards [hQ,nativeWindowCoordinates_base_ae D θ,nativeH1GradientField_base_ae D (W+H),hPcap]
      with y hqy hy hpv hpy hyK i
    have hY : Y.val (baseIndex (m+1) 1) y=y := by
      change (nativeWindowCoordinates D θ).val (baseIndex (m+1) 1) y=y
      rw [hy,hθcore y hyK,one_smul]
    have hP : P.val (baseIndex (m+1) 1) y=wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W+H)) y := hpv
    rw [hqy i,hY,hP]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i)
      (heq y (hKV hyK) _ ((hpy hyK).trans (by linarith)))
  obtain ⟨q,_hq,hqweak,hPiola⟩ := exists_actual_weighted_chart_full_flux_matching A hΩb a hEi
    p ε L hp hε hL b f0 hb hbc hf0 U G hG htrace (fun v => (hweak v).2)
    ξ η hξtarget K hKt hξcore hηcore
  have hQpiola : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ tsupport χ.toFun →∀ i,wkpBaseCoordinateCLM (Q i) y=
        (piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => q j x)) y) i := by
    filter_upwards [hQtrue,hPiola W hW] with y ht hp hy i
    exact (ht (hχK hy) i).trans (congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i) (hp (hχK hy)))
  have hload := actual_H1_Piola_flux_own_load_zero_on_core A a q hqweak χ
    (hχK.trans hKt) Q hQpiola
  exact ⟨W,J,C,Q,S,hWtrace,hW,hJ,hJcompact,hLip,hJ0,hrows,hQtrue,hload⟩

end WeightedCalderon.CriticalRegularity
