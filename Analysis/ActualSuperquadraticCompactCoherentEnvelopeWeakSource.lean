module
public import ActualSuperquadraticCompactWeightedInterface
public import ActualSuperquadraticGluedRegularReadout
public import ActualSuperquadraticSupportedTestRecovery
public import PhysicalObservedFullSource
public import SuperquadraticPhysicalInteriorPairing
public import PhysicalSmoothTestGradient

/-! ALL rough L2 forcing on the WHOLE physical enlarged domain.
The same constructed global H1 gluing is used as the actual observation.
For physical tests supported in the genuine open window covering ALL prescribed compact accessible K, including the whole frontier, whole-domain
test recovery gives the literal correct source, including interior loads.
The ENTIRE constructed plateau closure is compact and lies in the actual accessible set; these real envelope fields allow genuine shared completed observations on every overlap. No source is truncated to the exterior. Geometry/readouts are constructed
before all coefficients, loads and tests. Every genuine regular J agrees with this SAME G on EVERY interior plateau subroom. H01 packaging and Green residual
initialization are separate applications.
Codex AI; the actual closed Hilbert energy inverse,
dense H01 recovery and attributed physical trace/gluing proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ExteriorHilbert
open WeightedCalderon.Accessibility WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_superquadratic_compact_coherent_envelope_weak_source
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1))) ∪
        frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 2<p) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hΓK : frontier (D.carrier : Set (Space (m+1)))⊆K)
    (hKA : K⊆exteriorAccessible D.carrier a)
    (hKU : K⊆U) (hKhat : K⊆Dhat.carrier) :
    let S := frontier (Dhat.carrier : Set (Space (m+1)))
    let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
    let b := actualContinuousSourceBounds D p γ a hγ ha
    let e := testEmbedding D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
    let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
    ∃ (δ : ℝ) (W : Set (Space (m+1))) (hW : IsOpen W),
      0<δ ∧ K⊆W ∧ frontier (D.carrier : Set (Space (m+1)))⊆W ∧
      IsCompact (closure W) ∧ closure W⊆exteriorAccessible D.carrier a ∧
      W⊆U∩(Dhat.carrier : Set (Space (m+1))) ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩W,δ≤‖a x‖) ∧
      ∃ G : (partialDirichletH1 O S × M.toSubmodule) →L[ℝ]
          HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))),
        (∀ (u : partialDirichletH1 O S) (z : M.toSubmodule),
          restrictCLM O.isOpen.measurableSet
            (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val) ∧
        (∀ (u : partialDirichletH1 O S) (z : M.toSubmodule),
          (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
            =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩W)]
              fun x => actualSuperquadraticBoundaryLift D hp γ a hγ ha
                (exteriorInnerTrace D O S u) x+z.val x) ∧
        (∀ (Q : Opens (Space (m+1))) (hQD : (Q : Set (Space (m+1)))⊆D.carrier)
          (hQW : (Q : Set (Space (m+1)))⊆W)
          (J : M.toSubmodule→L[ℝ] HkSpaceOn (m+1) 1 (Q : Set (Space (m+1)))),
          (∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D (Q : Set (Space (m+1))) Q.isOpen φ) →
          ∀ (u : partialDirichletH1 O S) (z : M.toSubmodule),
            restrictCLM Q.isOpen.measurableSet
              (subset_univ (Q : Set (Space (m+1)))) (G (u,z))=
            physicalRegularInteriorPairReadout D O Q S hQD M.toSubmodule J (u,z)) ∧
        ∀ (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
          (hB : IsCoercive (exteriorMatrixForm O S bE))
          (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
          (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1)))),
          tsupport φ.1.toFun⊆W →
          let state := exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L G F
          let P := G state
          Integrable (fun x => ⟪wkpGradientCLM P x,
            fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
          Integrable (fun x => F x*φ.1.toFun x)
            (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
          (∫ x,∑ i,∑ j,bE i j x * (wkpGradientCLM P x) j *
            (gradient φ.1.toFun x) i
              ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
          (∫ x,⟪wkpGradientCLM P x,
            fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ
              ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
          ∫ x,F x*φ.1.toFun x
            ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))) := by
  dsimp only
  obtain ⟨δ,V,hV,I,χ,hχ,hχc,W,hW,hδ,_hKV,_hΓV,hVU,_hVc,_hVA,hband,hi,
    hχV,hKW,hΓW,hWV,hone,_hχzero,T,hTbase,_hRep,G,hG,hGweight⟩ :=
    exists_actual_superquadratic_compact_weighted_H1_interface D Dhat O hClosure hExterior
      hFront hp γ a hγ ha hne U hU K hK hΓK hKA hKU hKhat
  have hClWV : closure W⊆closure V := closure_mono hWV
  have hWc : IsCompact (closure W) :=
    _hVc.of_isClosed_subset isClosed_closure hClWV
  have hWA : closure W⊆exteriorAccessible D.carrier a := hClWV.trans _hVA
  have hWU : W⊆U∩(Dhat.carrier : Set (Space (m+1))) :=
    hWV.trans hVU
  have hΓO : frontier (D.carrier : Set (Space (m+1)))⊆
      frontier (O : Set (Space (m+1))) := by
    rw [hFront]
    exact subset_union_left
  refine ⟨δ,W,hW,hδ,hKW,hΓW,hWc,hWA,hWU,?_,G,?_,hGweight,?_,?_⟩
  · intro x hx
    exact hband x ⟨hx.1,hWV hx.2⟩
  · intro u z
    exact (hG u z).1
  · intro Q hQD hQW J hj u z
    exact actual_superquadratic_glued_regular_readout D hp γ a hγ ha
      O (frontier (Dhat.carrier : Set (Space (m+1)))) V hV I hi
        χ hχ hχc W hWV hone T hTbase G
        (fun u z => (hG u z).2) Q hQD hQW J hj u z
  intro bE hB F φ hφ
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
  let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
  let state := exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L G F
  let P := G state
  let Φ := testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ
  let Vφ := (restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1))))) Φ
  have hφDh := hφ.trans (hWU.trans inter_subset_right)
  obtain ⟨w,z,hw,hz,hrec⟩ :=
    exists_actual_superquadratic_supported_interface_test_recovery D Dhat O ⟨W,hW⟩ hΓO
      hExterior (hWU.trans inter_subset_right) hp γ a hγ ha V hV I hi
      χ hχ hχc hχV hone T hTbase G hG φ hφ
  let X := L state.1+state.2.val
  have hX : (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM P x))
      =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩W)]
        (X : Space (m+1) → Space (m+1)) := by
    have ha := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : (D.carrier : Set (Space (m+1)))∩W⊆D.carrier)
      (Lp.coeFn_add (L state.1) state.2.val)
    filter_upwards [hGweight state.1 state.2,ha] with x hx hax
    simp only [Pi.add_apply] at hax
    exact hx.trans hax.symm
  have hPair := actual_superquadratic_interior_pairing_on_window
    D hp γ a hγ ha W hW X P Vφ hX
      (physicalTestRestriction_gradient_zero_off_support D.carrier W φ hφ)
  have hTestD := physicalTestRestriction_gradient_ae D.carrier φ
  have hIntAE :
      (fun x => ⟪wkpGradientCLM P x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM Vφ x)⟫_ℝ)
        =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
      (fun x => ⟪wkpGradientCLM P x,
        fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ) := by
    filter_upwards [hTestD] with x hx
    rw [hx]
  refine ⟨hPair.1.congr hIntAE,?_⟩
  have hInner := hPair.2.trans (integral_congr_ae hIntAE)
  have hEq0 := exteriorFullWindowSource_equation O Dhat.carrier S bE hB
    M.toSubmodule L G F w z
  dsimp only at hEq0
  have hEq := hEq0.2
  change L w+z.val=actualSuperquadraticGradient D hp γ a hγ ha Vφ at hz
  rw [hz,hInner] at hEq
  have hGradP := wkpGradientCLM_restrictCLM_ae O.isOpen.measurableSet
    (subset_univ (O : Set (Space (m+1)))) P
  rw [(hG state.1 state.2).1] at hGradP
  have hTestO : (wkpGradientCLM w.val : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        gradient φ.1.toFun := by
    rw [hw]
    exact physicalTestRestriction_gradient_ae O φ
  have hExt :
      (∫ x,∑ i,∑ j,bE i j x *
        (wkpGradientCLM state.1.val x) j*(wkpGradientCLM w.val x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) =
      ∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM P x) j*
        (gradient φ.1.toFun x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))) := by
    apply integral_congr_ae
    filter_upwards [hGradP,hTestO] with x hx hy
    rw [hx,hy]
  have hBase :
      (coupledWindowBaseReadout Dhat.carrier G (w,z) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))] φ.1.toFun := by
    change (wkpBaseCoordinateCLM
      (restrictCLM Dhat.carrier.isOpen.measurableSet
        (subset_univ (Dhat.carrier : Set (Space (m+1)))) (G (w,z))) :
        Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))] φ.1.toFun
    have hr := congrArg
      (fun Q : HkSpaceOn (m+1) 1 (Dhat.carrier : Set (Space (m+1))) =>
        (wkpBaseCoordinateCLM Q : Space (m+1) → ℝ)) hrec
    exact (Filter.EventuallyEq.of_eq hr).trans
      (physicalTestRestriction_base_ae Dhat.carrier φ)
  have hLoadAE :
      (fun x => F x*coupledWindowBaseReadout Dhat.carrier G (w,z) x)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))] fun x => F x*φ.1.toFun x := by
    filter_upwards [hBase] with x hx
    rw [hx]
  have hLoad := integral_congr_ae hLoadAE
  rw [hExt,hLoad] at hEq
  exact ⟨hEq0.1.congr hLoadAE,hEq⟩

end WeightedCalderon.PhysicalExterior
