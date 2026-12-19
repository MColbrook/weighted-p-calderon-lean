module

public import JointNormalCoreSystem
public import JointFullNormalRows

/-! True curved-core joint construction retaining every actual normal row.
A stronger NEW source endpoint selects the same kinds of actual joint map,
native fluxes and coefficient/load graphs, and retains BOTH main/reference
L2 chain identities together with the real ALL-H1 equation. All rows are
proved by the genuine native construction; no desired equation or chain is
assumed. 
Reuse attributed JointNormalCoreSystem proof of the actual smooth localization,
state range and literal raw source matching; JointFullNormalRows supplies
the actual retained rows. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_joint_normal_core_rows {m : ℕ} [Fact (0 < m+1)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hθ : EqOn (fun x => θ x) (fun _ => 1) V)
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b)
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hWtrace : lowerOrderCLM (by omega : 1 ≤ 2) W ∈ wkp0SubmoduleOn)
    (M D0 : ℝ) (hM : 0 ≤ M) (hD0 : 0 ≤ D0)
    (hPcap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W+H)) x‖≤M)
    (hHcap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) x‖≤D0) :
    let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
      ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
    let Y := nativeWindowCoordinates D θ
    let P := nativeH1GradientField D (W+H)
    let R := nativeH1NormalReferenceField D W H (Fin.last m)
    ∃ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
      (C : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
      (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
      (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      ContDiff ℝ 1 J ∧ HasCompactSupport J ∧ LipschitzWith C J ∧ J 0=0 ∧
      NativeJointFluxPairRows J Y P R Q S ∧
      (∀ i j,‖A i j‖≤C ∧ ‖B i j‖≤C) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
        (∀ i,wkpBaseCoordinateCLM (Q i) x=cappedUnshiftedChartFlux E p ε L b (x,P.val (baseIndex (m+1) 1) x) i) ∧
        (∀ i,wkpBaseCoordinateCLM (S i) x=cappedUnshiftedChartFlux E p ε L b (x,R.val (baseIndex (m+1) 1) x) i) ∧
        (∀ i j,A i j x=(cappedChartStateTensor E p ε L b x (P.val (baseIndex (m+1) 1) x)
          (EuclideanSpace.single j (1 : ℝ))) i) ∧
        (∀ i j,B i j x=(cappedChartStateTensor E p ε L b x (R.val (baseIndex (m+1) 1) x)
          (EuclideanSpace.single j (1 : ℝ))) i) ∧
        (∀ i l,GQ i l x=fderiv ℝ (cappedUnshiftedChartFlux E p ε L b)
          (x,P.val (baseIndex (m+1) 1) x) (EuclideanSpace.single l (1 : ℝ),0) i) ∧
        (∀ i l,GS i l x=fderiv ℝ (cappedUnshiftedChartFlux E p ε L b)
          (x,R.val (baseIndex (m+1) 1) x) (EuclideanSpace.single l (1 : ℝ),0) i)) ∧
      (∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i)=
        (∑ j,multiplicationCoefficientOperator A i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM (Fin.last m) (W+H))))+
            GQ i (Fin.last m)) ∧
      (∀ i l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S i)=
        multiplicationCoefficientOperator B i (Fin.last m)
          (wkpCoordinateCLM (singleDerivIndex (m+1) l) (partialDerivCLM (Fin.last m) (W+H)))+
          (∑ j,multiplicationCoefficientOperator B i j (nativeTangentDatumRow H (Fin.last m) l j))+
            GS i l) ∧
      ∀ v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear (nativeNormalSkewCoefficient A B (Fin.last m))
          (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM (Fin.last m) (W+H)))
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v)=
            -(∑ i,⟪nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i,
              wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ) := by
  intro D Y P R
  let r : ℝ := M+2*D0+1
  obtain ⟨O,_hO,hKO,_hOt,hBuild⟩ :=
    exists_actual_uniform_capped_chart_flux_localization E hE hEi K hK hKt
  obtain ⟨J,C,hJ,hJcompact,hLip,hJ0,heq,hderiv⟩ := hBuild p ε L hε hL b hb r
  obtain ⟨Q,S,hQ,hS,hDQ,hDS,hzero,_hweak,_hlaw⟩ :=
    exists_actual_joint_flux_reference_own_normal_law J hJ C hLip hJ0 Y P R
      (native_halfspace_normal_reference_input_difference_mem_H10 W H hWtrace)
  have hrows : NativeJointFluxPairRows J Y P R Q S := ⟨hQ,hS,hDQ,hDS,hzero⟩
  obtain ⟨A,B,GQ,GS,hA,hB,hABcap,hGQ,hGS,hmain,href,hLaw⟩ :=
    exists_actual_joint_full_normal_rows J hJ C hLip Y W H Q S hrows
  have hcore : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
      Y.val (baseIndex (m+1) 1) x=x ∧
      (∀ l,Y.val (singleDerivIndex (m+1) l) x=EuclideanSpace.single l (1 : ℝ)) ∧
      ‖P.val (baseIndex (m+1) 1) x‖ < r ∧ ‖R.val (baseIndex (m+1) 1) x‖ < r := by
    filter_upwards [nativeWindowCoordinates_actual_core_rows D θ V hV hθ,
      nativeH1GradientField_base_ae D (W+H),hPcap,hHcap,
      native_full_normal_reference_range_ae D W H (Fin.last m)] with x hy hp hpc hhc hrc hx
    have hpy : ‖P.val (baseIndex (m+1) 1) x‖≤M := by rw [hp];exact hpc hx
    change ‖R.val (baseIndex (m+1) 1) x‖≤‖P.val (baseIndex (m+1) 1) x‖+
      2*‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) x‖ at hrc
    obtain ⟨hY,hDY⟩ := hy (hKV hx)
    refine ⟨hY,hDY,?_,?_⟩ <;> dsimp only [r] <;> linarith
  have htrue : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
      (∀ i,wkpBaseCoordinateCLM (Q i) x=cappedUnshiftedChartFlux E p ε L b (x,P.val (baseIndex (m+1) 1) x) i) ∧
      (∀ i,wkpBaseCoordinateCLM (S i) x=cappedUnshiftedChartFlux E p ε L b (x,R.val (baseIndex (m+1) 1) x) i) ∧
      (∀ i j,A i j x=(cappedChartStateTensor E p ε L b x (P.val (baseIndex (m+1) 1) x)
        (EuclideanSpace.single j (1 : ℝ))) i) ∧
      (∀ i j,B i j x=(cappedChartStateTensor E p ε L b x (R.val (baseIndex (m+1) 1) x)
        (EuclideanSpace.single j (1 : ℝ))) i) ∧
      (∀ i l,GQ i l x=fderiv ℝ (cappedUnshiftedChartFlux E p ε L b)
        (x,P.val (baseIndex (m+1) 1) x) (EuclideanSpace.single l (1 : ℝ),0) i) ∧
      (∀ i l,GS i l x=fderiv ℝ (cappedUnshiftedChartFlux E p ε L b)
        (x,R.val (baseIndex (m+1) 1) x) (EuclideanSpace.single l (1 : ℝ),0) i) := by
    have ha := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA i))
    have hb' := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hB i))
    have hgq := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hGQ i))
    have hgs := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hGS i))
    filter_upwards [hcore,hQ,hS,ha,hb',hgq,hgs] with x hc hq hs ha hbx hgq hgs hx
    obtain ⟨hy,hdy,hp,hr⟩ := hc hx
    have hdP : fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x)=
        fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (x,P.val (baseIndex (m+1) 1) x) := by
      rw [hy]
      exact hderiv x (hKO hx) _ hp
    have hdR : fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x)=
        fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (x,R.val (baseIndex (m+1) 1) x) := by
      rw [hy]
      exact hderiv x (hKO hx) _ hr
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i
      rw [hq i,hy]
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i) (heq x (hKO hx) _ hp.le)
    · intro i
      rw [hs i,hy]
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i) (heq x (hKO hx) _ hr.le)
    · intro i j
      rw [ha i j]
      unfold jointFluxStateEntry
      rw [hdP]
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i)
        (capped_chart_joint_state_derivative E hE hEi p ε L hε hL b hb x _ _ (hKt hx))
    · intro i j
      rw [hbx i j]
      unfold jointFluxStateEntry
      rw [hdR]
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z i)
        (capped_chart_joint_state_derivative E hE hEi p ε L hε hL b hb x _ _ (hKt hx))
    · intro i l
      rw [hgq i l,hdP,hdy l]
    · intro i l
      rw [hgs i l,hdR,hdy l]
  exact ⟨J,C,Q,S,A,B,GQ,GS,hJ,hJcompact,hLip,hJ0,hrows,hABcap,htrue,hmain,href,hLaw⟩

end WeightedCalderon.CriticalRegularity
