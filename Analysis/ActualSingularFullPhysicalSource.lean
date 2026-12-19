module
public import ActualSingularH10TestRecovery
public import PhysicalEnlargedExteriorReadout
public import PhysicalObservedFullSource
public import PhysicalTwoWeightedTensorPairing

/-! The EXACT singular DATA enlarged H01 source solves the ORIGINAL full
physical two-side variational equation against EVERY actual H01(Dhat)
test in the literal finite-energy constrained form domain. Both tensor
terms and the load are genuinely integrable. The source itself has true
critical-gradient constraint and finite original tensor energy. No smooth
support, regular-window restriction, global upper bound on the singular
tensor, arbitrary reconstruction, or source/PDE certificate is supplied.
One actual G is constructed before ALL exterior matrices and ALL loads.
Codex AI; attributed exact singular completion/range,
physical trace/gluing, Hilbert solve and tensor square-root proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.GraphSpace.ZeroTrace
open WeightedCalderon.WeakProblem WeightedCalderon.ExteriorHilbert
open WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_singular_full_physical_source
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1)))∪frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0) :
    let S := frontier (Dhat.carrier : Set (Space (m+1)))
    let M := actualSingularInteriorSpace D hp γ a hγ ha
    let L := actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O S
    let hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
      rw [hFront]; exact subset_union_right
    ∃ (G : (partialDirichletH1 O S) × M.toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he : ∀ u z,restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))) (G (u,z))=u.val),
      ∀ (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
        (hB : IsCoercive (exteriorMatrixForm O S bE)),
        let Q := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M.toSubmodule L G he
        (∀ F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))),
          (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
            wkpGradientCLM (Q F).val x=0) ∧
          Integrable (fun x => ⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM (Q F).val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) ∧
        (∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
          (Φ : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1)))),
          (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
            wkpGradientCLM Φ.val x=0) →
          Integrable (fun x => ⟪wkpGradientCLM Φ.val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier) →
          Integrable (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
            (wkpGradientCLM Φ.val x) i)
              (SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) ∧
          Integrable (fun x => ⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
          Integrable (fun x => F x*wkpBaseCoordinateCLM Φ.val x)
            (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
          (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
            (wkpGradientCLM Φ.val x) i
              ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
          (∫ x,⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ
              ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
          ∫ x,F x*wkpBaseCoordinateCLM Φ.val x
            ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) := by
  dsimp only
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let M := actualSingularInteriorSpace D hp γ a hγ ha
  let L := actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O S
  have hDDhat : (D.carrier : Set (Space (m+1)))⊆Dhat.carrier := subset_closure.trans hClosure
  have hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior]; exact sdiff_subset
  have hΓhatO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_right
  obtain ⟨G,hG⟩ := exists_actual_singular_globalH1_coupling D Dhat O
    hClosure hExterior hFront hp hp2 γ a hγ ha hne
  let he := fun u z => (hG u z).1
  refine ⟨G,he,?_⟩
  intro bE hB
  let Q := exteriorEnlargedH10Source Dhat O hΓhatO bE hB M.toSubmodule L G he
  let state := fun F => exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L G F
  let X := fun F => L (state F).1+(state F).2.val
  have hQweight (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1)))) :
      (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (Q F).val x))
        =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
          (X F : Space (m+1) → Space (m+1)) := by
    have hg := exteriorEnlargedH10Source_gradient_ae Dhat O hΓhatO bE hB
      M.toSubmodule L G he F
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDDhat hg,
      (hG (state F).1 (state F).2).2.2.1] with x hx hy
    exact (congrArg (tensorSqrt p (γ x) (a x)) hx).trans hy
  refine ⟨?_,?_⟩
  · intro F
    have hg := exteriorEnlargedH10Source_gradient_ae Dhat O hΓhatO bE hB
      M.toSubmodule L G he F
    refine ⟨?_,(physical_tensor_pairing_of_two_weighted_fields D p hp γ a
      (smoothWeight_nonneg_ae D hγ) (X F) (X F) (wkpGradientCLM (Q F).val)
        (wkpGradientCLM (Q F).val) (hQweight F) (hQweight F)).1⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDDhat hg,
      (hG (state F).1 (state F).2).2.2.2] with x hx hc hax
    exact hx.trans (hc hax)
  · intro F Φ hCrit hEnergy
    let PΦ := zeroExtendWkp0 Dhat.carrier.isOpen.measurableSet Φ
    have hΦgrad := wkpGradientCLM_restrictCLM_ae Dhat.carrier.isOpen.measurableSet
      (subset_univ (Dhat.carrier : Set (Space (m+1)))) PΦ
    rw [restrict_zeroExtend_H10 Dhat.carrier Φ] at hΦgrad
    have hΦD := ae_restrict_of_ae_restrict_of_subset hDDhat hΦgrad
    have hCP : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
        wkpGradientCLM PΦ x=0 := by
      filter_upwards [hΦD,hCrit] with x hx hc hax
      exact hx.symm.trans (hc hax)
    have hEP : Integrable (fun x => ⟪wkpGradientCLM PΦ x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM PΦ x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier) := by
      apply hEnergy.congr
      filter_upwards [hΦD] with x hx
      rw [hx]
    obtain ⟨w,z,hw,hz,hrec⟩ := exists_actual_singular_H10_test_recovery D Dhat O
      hExterior hFront hp hp2 γ a hγ ha hne G
        (fun u z => ⟨(hG u z).1,(hG u z).2.1⟩) Φ hCP hEP
    let Y := L w+z.val
    have hY : (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM Φ.val x))
        =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
          (Y : Space (m+1) → Space (m+1)) := by
      filter_upwards [hΦD,hz] with x hx hy
      exact (congrArg (tensorSqrt p (γ x) (a x)) hx).trans hy.symm
    have hPair := physical_tensor_pairing_of_two_weighted_fields D p hp γ a
      (smoothWeight_nonneg_ae D hγ) (X F) Y (wkpGradientCLM (Q F).val)
        (wkpGradientCLM Φ.val) (hQweight F) hY
    have hEq0 := exteriorFullWindowSource_equation O Dhat.carrier S bE hB
      M.toSubmodule L G F w z
    dsimp only at hEq0
    have hEq := hEq0.2
    rw [hPair.2] at hEq
    have hQO := exteriorEnlargedH10Source_restrict_exterior Dhat O hΓhatO hODhat
      bE hB M.toSubmodule L G he F
    have hGradQ := wkpGradientCLM_restrictCLM_ae O.isOpen.measurableSet hODhat (Q F).val
    rw [hQO] at hGradQ
    have hGradW := wkpGradientCLM_restrictCLM_ae O.isOpen.measurableSet
      (subset_univ (O : Set (Space (m+1)))) PΦ
    rw [←hw] at hGradW
    have hΦO := ae_restrict_of_ae_restrict_of_subset hODhat hΦgrad
    have hExtAE :
        (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (state F).1.val x) j*
          (wkpGradientCLM w.val x) i)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
          (wkpGradientCLM Φ.val x) i := by
      filter_upwards [hGradQ,hGradW,hΦO] with x hx hy hφ
      rw [hx,hy,←hφ]
    have hExt := integral_congr_ae hExtAE
    have hBase : coupledWindowBaseReadout Dhat.carrier G (w,z)=wkpBaseCoordinateCLM Φ.val :=
      congrArg wkpBaseCoordinateCLM hrec
    have hLoadAE :
        (fun x => F x*coupledWindowBaseReadout Dhat.carrier G (w,z) x)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
            fun x => F x*wkpBaseCoordinateCLM Φ.val x := by
      filter_upwards with x
      rw [hBase]
    refine ⟨(exteriorMatrixForm_integral O S bE (state F).1 w).1.congr hExtAE,
      hPair.1,hEq0.1.congr hLoadAE,?_⟩
    rw [hExt,integral_congr_ae hLoadAE] at hEq
    exact hEq

end WeightedCalderon.PhysicalExterior
