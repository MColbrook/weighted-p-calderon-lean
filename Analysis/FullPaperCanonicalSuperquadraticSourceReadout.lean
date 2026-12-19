module
public import FullPaperBoundedWeightedReadoutBridge
public import FullPaperSuperquadraticWeightedGradientSourceBridge
public import FullPaperCanonicalSuperquadraticKernelProperties
public import ContinuousBoundarySourceSpecification
public import ContinuousSuperquadraticRoughPairing
public import SuperquadraticRegularEquation
/-! Full rough compact-source/form-Hilbert and local H1 readout for the SAME
canonical weighted source and kernel. All readouts precede every rough load;
the actual weighted completion, ALL form tests and actual PDE are retained. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory SobolevSpace.GraphSpace EllipticPdes
open WeightedCalderon.GreenSource WeightedCalderon.SuperquadraticSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩

theorem canonical_superquadratic_source_readout
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Gamma : Set (Space (m+1)))
    (hGamma : Gamma ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hNon : ∀ P∈Gamma,a P≠0)
    (haR : ContDiffOn ℝ ∞ a
      (boundaryJoinedRegular (D.carrier : Set (Space (m+1))) a Gamma)) :
    let R := boundaryJoinedRegularOpen D a ha Gamma
    let G := continuousSuperquadraticGreenKernel (toSourceDomain D)
      hp gamma a hgamma ha Gamma hGamma hNon haR
    HasSuperquadraticGreenSource D p gamma a R G := by
  intro R G
  let Ds := toSourceDomain D
  let b := actualContinuousSourceBounds Ds p gamma a hgamma ha
  let M := (WeightedCompletion.weightedGradientClosure
    (μ := (volume : Measure (Space (m+1))))
    (Ω := (D.carrier : Set (Space (m+1)))) b.upper hp b.upper_nonneg
    gamma a b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp).toSubmodule
  have hM : weightedGradientSpace D.carrier p gamma a=M :=
    weightedGradientSpace_eq_superquadratic_source D.carrier b.upper hp
      b.upper_nonneg gamma a b.weight_measurable b.weight_nonneg
      b.weight_upper b.field_memLp
  let J : M →L[ℝ] weightedGradientSpace D.carrier p gamma a :=
    (Submodule.inclusion hM.ge).mkContinuous 1 (by intro z; change ‖z‖≤1*‖z‖; simp)
  let Jinv : weightedGradientSpace D.carrier p gamma a →L[ℝ] M :=
    (Submodule.inclusion hM.le).mkContinuous 1 (by intro z; change ‖z‖≤1*‖z‖; simp)
  have hJI (z : M) : Jinv (J z)=z := by apply Subtype.ext; rfl
  have hIJ (z : weightedGradientSpace D.carrier p gamma a) : J (Jinv z)=z := by
    apply Subtype.ext
    rfl
  let tn := continuousBoundarySourceOperator Ds hp gamma a hgamma ha Gamma hGamma hNon
  let T := fun K hK hKR => J.comp (tn K hK hKR)
  let e := testEmbedding Ds b.upper hp b.upper_nonneg gamma a
    b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
  have he (phi : SmoothTest D.carrier) :
      ((e phi).val : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
        fun x => linearizedSqrtAction p (gamma x) (a x) (gradient phi.toFun x) :=
    by simpa only [tensorSqrt_apply,linearizedSqrtAction_eq_source] using!
      coeFn_testEmbedding Ds b.upper hp b.upper_nonneg gamma a
        b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp phi
  have hTest (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K⊆R)
      (F : Lp ℝ 2 (domainMeasure D.carrier))
      (hF : ∀ᵐ x ∂domainMeasure D.carrier,x∉K → F x=0)
      (phi : SmoothTest D.carrier) :
      ⟪tn K hK hKR F,e phi⟫_ℝ=∫ x,F x*phi x ∂domainMeasure D.carrier :=
    continuousBoundarySourceOperator_tested Ds hp gamma a hgamma ha
      Gamma hGamma hNon K hK hKR F hF phi
  refine ⟨T,?_,?_⟩
  · intro K hK hKR F hF
    refine ⟨?_,?_⟩
    · intro phi
      have hAe : (fun x => ⟪(tn K hK hKR F).val x,(e phi).val x⟫_ℝ)
          =ᵐ[domainMeasure D.carrier]
          fun x => ⟪(T K hK hKR F).val x,
            linearizedSqrtAction p (gamma x) (a x) (gradient phi.toFun x)⟫_ℝ := by
        filter_upwards [he phi] with x hx
        rw [hx]
        rfl
      refine ⟨(L2.integrable_inner (𝕜 := ℝ) (tn K hK hKR F).val (e phi).val).congr hAe,?_⟩
      have ht := hTest K hK hKR F hF phi
      change ⟪(tn K hK hKR F).val,(e phi).val⟫_ℝ=_ at ht
      rw [L2.inner_def] at ht
      exact (integral_congr_ae hAe).symm.trans ht
    · intro z hz
      have hnz : Jinv z=tn K hK hKR F := by
        apply continuousBoundarySourceOperator_unique Ds hp gamma a hgamma ha
          Gamma hGamma hNon K hK hKR F hF
        intro phi
        change ⟪(Jinv z).val,(e phi).val⟫_ℝ=_
        rw [L2.inner_def]
        have hAe : (fun x => ⟪(Jinv z).val x,(e phi).val x⟫_ℝ)
            =ᵐ[domainMeasure D.carrier]
            fun x => ⟪z.val x,linearizedSqrtAction p (gamma x) (a x)
              (gradient phi.toFun x)⟫_ℝ := by
          filter_upwards [he phi] with x hx
          rw [hx]
          rfl
        exact (integral_congr_ae hAe).trans (hz phi)
      exact (hIJ z).symm.trans (congrArg J hnz)
  · intro K L hK hL hKR hLR
    have hUnion : K∪L ⊆ (R : Set (Space (m+1))) := union_subset hKR hLR
    obtain ⟨V,hV,hKV,hVC,hVR,In,hi,_hBound⟩ :=
      exists_boundaryJoined_representative Ds b.lower b.upper b.radius hp
        b.lower_pos b.upper_nonneg b.radius_pos gamma a
        b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper b.field_memLp
        b.weight_lower_point b.weight_upper_point b.field_upper_point ha
        Gamma hGamma hNon (K∪L) (hK.union hL) hUnion
    let V0 : TopologicalSpace.Opens (Space (m+1)) := ⟨V,hV⟩
    let Ip := In.comp Jinv
    let I := fun z => ofNativeHk (Ip z)
    have hRead : IsWeightedLocalReadout D p gamma a V I := by
      apply isWeightedLocalReadout_of_native D p gamma a V hV Ip (fun phi => J (e phi))
      · intro phi
        exact he phi
      · intro phi
        change In (Jinv (J (e phi)))=_
        rw [hJI]
        exact hi phi
    refine ⟨V0,I,hKV,hVR,hRead,?_⟩
    intro F hF
    have hState : I (T K hK hKR F)=ofNativeHk (In (tn K hK hKR F)) := by
      change ofNativeHk (In (Jinv (J (tn K hK hKR F))))=_
      rw [hJI]
    have hVO : V ⊆ D.carrier :=
      (subset_closure.trans hVR).trans
        ((Accessibility.boundaryJoinedRegular_subset_regular D.carrier a Gamma).trans
          inter_subset_left)
    have hIV (k : Space (m+1) → ℝ) (hk : ∀ x∉V,k x=0) :
        (∫ x,k x ∂domainMeasure D.carrier)=∫ x,k x ∂domainMeasure V0 := by
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hk x (fun hxV => hx (hVO hxV)))).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hk).symm
    refine ⟨?_,?_,?_⟩
    · have hPDE : IsLocalMatrixSource V0 (linearizedConductivity p gamma a) F
          (ofNativeHk (In (tn K hK hKR F))) := by
        intro phi
        let phiD : SmoothTest D.carrier :=
          ⟨phi.toFun,phi.contDiff,phi.hasCompactSupport,phi.tsupport_subset.trans hVO⟩
        have hw := source_equation_regular_test Ds b.upper hp b.upper_nonneg gamma a
          b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
          V hV In hi F (tn K hK hKR F) (hTest K hK hKR F hF) phiD phi.tsupport_subset
        let flux := fun x => ⟪WeightedCalderon.fluxDerivative p (gamma x) (a x)
          (wkpGradientCLM (In (tn K hK hKR F)) x),gradient phi.toFun x⟫_ℝ
        have hFlux : ∀ x∉V,flux x=0 := by
          intro x hx
          have hs : x∉tsupport phi.toFun := fun hh => hx (phi.tsupport_subset hh)
          have hg : gradient phi.toFun x=0 := by
            simp only [gradient,fderiv_of_notMem_tsupport ℝ hs,map_zero]
          simp only [flux,hg,inner_zero_right]
        have hLoad : ∀ x∉V,F x*phi x=0 := by
          intro x hx
          rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (phi.tsupport_subset hh)),mul_zero]
        have hAe : matrixPairDensity (linearizedConductivity p gamma a)
            (h1Gradient (ofNativeHk (In (tn K hK hKR F)))) (gradient phi.toFun)
            =ᵐ[domainMeasure V0] flux := by
          filter_upwards [h1Gradient_eq_native_ae
            (ofNativeHk (In (tn K hK hKR F)))] with x hx
          rw [matrixPairDensity_linearized_eq_flux,hx]
          rfl
        refine ⟨(hw.1.mono_measure (Measure.restrict_mono hVO le_rfl)).congr hAe.symm,
          hw.2.1.mono_measure (Measure.restrict_mono hVO le_rfl),?_⟩
        exact (integral_congr_ae hAe).trans
          ((hIV flux hFlux).symm.trans (hw.2.2.trans (hIV (fun x => F x*phi x) hLoad)))
      exact (congrArg (IsLocalMatrixSource V0 (linearizedConductivity p gamma a) F) hState).mpr hPDE
    · have hRepresentation : ∀ᵐ x ∂domainMeasure V0,
          Integrable (fun y => G (x,y)*F y) (domainMeasure D.carrier) ∧
          hkBase (ofNativeHk (In (tn K hK hKR F))) x=
            ∫ y,G (x,y)*F y ∂domainMeasure D.carrier := by
        have hRows := continuousSuperquadraticGreenKernel_source_rows_integrable_ae
          Ds hp gamma a hgamma ha Gamma hGamma hNon haR K hK hKR F hF
        have hPotential := continuousSuperquadraticKernelSourcePotential_ae_observation
          Ds hp gamma a hgamma ha Gamma hGamma hNon haR K hK hKR F hF
          V hV (subset_closure.trans hVR) In hi
        have hRowsV := hRows.filter_mono (ae_mono
          (Measure.restrict_mono (subset_closure.trans hVR) le_rfl))
        filter_upwards [hRowsV,hPotential] with x hx hp
        refine ⟨hx,?_⟩
        simpa only [hkBase_eq_native,toNative_ofNative_Hk] using! hp.symm
      exact (congrArg (fun U : Hk (m+1) 1 V => ∀ᵐ x ∂domainMeasure V0,
        Integrable (fun y => G (x,y)*F y) (domainMeasure D.carrier) ∧
        hkBase U x=∫ y,G (x,y)*F y ∂domainMeasure D.carrier) hState).mpr hRepresentation
    · intro z
      have hp := continuousBoundarySourceOperator_all_form_observation Ds hp gamma a
        hgamma ha Gamma hGamma hNon K hK hKR F hF
        V hV (union_subset_iff.mp hKV).1 (subset_closure.trans hVR) In hi (Jinv z)
      simpa only [I,Ip,ContinuousLinearMap.comp_apply,hkBase_eq_native,
        toNative_ofNative_Hk] using! hp

end PalomarPaper
end
