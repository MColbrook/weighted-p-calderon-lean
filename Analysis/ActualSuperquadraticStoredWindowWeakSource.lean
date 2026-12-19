module
public import ActualSuperquadraticStoredWindowTestRecovery
public import ActualSuperquadraticWindowWeightedGradient
public import SuperquadraticPhysicalInteriorPairing
public import PhysicalSmoothTestGradient
public import PhysicalObservedFullSource
public import ActualSuperquadraticH10Embedding
public import GlobalPhysicalInterfaceTests
public import PhysicalBoundaryVolumeNull
public import ActualSuperquadraticRegularInteriorField
public import SuperquadraticUnionH1
/-! ALL rough enlarged-domain loads supported in the SAME stored compact window.
The stored test recovery and literal weighted field yield the true split weak law
for the SAME full-pair source; the on-room/off-support split treats interior
loads as well as exterior ones. Codex AI; directly adapted with attribution
from ActualSuperquadraticCoupledWindowSource and stored-window recovery. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.Accessibility WeightedCalderon.ExteriorHilbert
open Set MeasureTheory TopologicalSpace
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

theorem SuperquadraticCompactGreenWindow.split_weak_source
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hp : 2<p) (γ : X→ℝ) (a : X→X)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X))
    (T : Set X) (g : CalderonN.MetricField (m+1)) (K : Set X)
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K)
    (hΓD : frontier (D.carrier : Set X)⊆frontier (O : Set X))
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set X))
    (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X),
      x∉w.nativeWindow.room → F x=0)
    (φ : TestFunctionOn (m+1) (univ : Set X))
    (hφ : tsupport φ.1.toFun⊆w.nativeWindow.room) :
    let S := frontier (Dhat.carrier : Set X)
    let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
    let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
    let state := exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L w.gluing F
    let P := w.gluing state
    Integrable (fun x => ⟪wkpGradientCLM P x,
      fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ)
        (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
    Integrable (fun x => F x*φ.1.toFun x)
      (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)) ∧
    (∫ x,∑ i,∑ j,bE i j x * (wkpGradientCLM P x) j *
      (gradient φ.1.toFun x) i
        ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
    (∫ x,⟪wkpGradientCLM P x,
      fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ
        ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
    ∫ x,F x*φ.1.toFun x
      ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X) := by
  dsimp only
  let W : Set X := w.nativeWindow.room
  have hW : IsOpen W := w.nativeWindow.room.isOpen
  have hWInside : W⊆Dhat.carrier := w.nativeWindow.inside
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
  let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
  let state := exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L w.gluing F
  let P := w.gluing state
  let Φ := testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ
  let Vφ := (restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1))))) Φ
  have hφDh := hφ.trans hWInside
  obtain ⟨uTest,z,hw,hz,hrec⟩ :=
    SuperquadraticCompactGreenWindow.test_recovery
      D Dhat O hp γ a hγ ha bE hB hΓO T g K w hΓD hExterior φ hφDh
  have hGw := SuperquadraticCompactGreenWindow.weighted_gradient
    D Dhat O hp γ a hγ ha bE hB hΓO T g K w state.1 state.2
  have hGweight := ae_restrict_of_ae_restrict_of_subset
    (show (D.carrier : Set X)∩W⊆(D.carrier : Set X)∩(w.sourceRoom : Set X) from
      fun x hx => ⟨hx.1,w.nativeWindow.room_inside hx.2⟩) hGw
  let field := L state.1+state.2.val
  have hX : (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM P x))
      =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩W)]
        (field : Space (m+1) → Space (m+1)) := by
    have ha := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : (D.carrier : Set (Space (m+1)))∩W⊆D.carrier)
      (Lp.coeFn_add (L state.1) state.2.val)
    filter_upwards [hGweight,ha] with x hx hax
    simp only [Pi.add_apply] at hax
    exact hx.trans hax.symm
  have hPair := actual_superquadratic_interior_pairing_on_window
    D hp γ a hγ ha W hW field P Vφ hX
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
    M.toSubmodule L w.gluing F uTest z
  dsimp only at hEq0
  have hEq := hEq0.2
  change L uTest+z.val=actualSuperquadraticGradient D hp γ a hγ ha Vφ at hz
  rw [hz,hInner] at hEq
  have hGradP := wkpGradientCLM_restrictCLM_ae O.isOpen.measurableSet
    (subset_univ (O : Set (Space (m+1)))) P
  rw [w.exterior state.1 state.2] at hGradP
  have hTestO : (wkpGradientCLM uTest.val : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        gradient φ.1.toFun := by
    rw [hw]
    exact physicalTestRestriction_gradient_ae O φ
  have hExt :
      (∫ x,∑ i,∑ j,bE i j x *
        (wkpGradientCLM state.1.val x) j*(wkpGradientCLM uTest.val x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) =
      ∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM P x) j*
        (gradient φ.1.toFun x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))) := by
    apply integral_congr_ae
    filter_upwards [hGradP,hTestO] with x hx hy
    rw [hx,hy]
  have hBase :
      (coupledWindowBaseReadout ⟨W,hW⟩ w.gluing (uTest,z) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) W] φ.1.toFun := by
    change (wkpBaseCoordinateCLM
      (restrictCLM hW.measurableSet (subset_univ W) (w.gluing (uTest,z))) :
        Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) W] φ.1.toFun
    have hr := congrArg
      (fun Q : HkSpaceOn (m+1) 1 W =>
        (wkpBaseCoordinateCLM Q : Space (m+1) → ℝ)) hrec
    exact (Filter.EventuallyEq.of_eq hr).trans
      (physicalTestRestriction_base_ae ⟨W,hW⟩ φ)
  have hDHatBase := restrictCLM_apply_ae Dhat.carrier.isOpen.measurableSet
    (subset_univ (Dhat.carrier : Set X)) (w.gluing (uTest,z)) (baseIndex (m+1) 1)
  have hWBase := restrictCLM_apply_ae hW.measurableSet (subset_univ W)
    (w.gluing (uTest,z)) (baseIndex (m+1) 1)
  have hBaseW : (coupledWindowBaseReadout Dhat.carrier w.gluing (uTest,z) : X→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) W] φ.1.toFun :=
    (hDHatBase.filter_mono (ae_mono (domainMeasure_le hWInside))).trans
      (hWBase.symm.trans hBase)
  have hBaseImp : ∀ᵐ x ∂(volume : Measure X),x∈W →
      coupledWindowBaseReadout Dhat.carrier w.gluing (uTest,z) x=φ.1.toFun x :=
    (ae_restrict_iff' hW.measurableSet).mp hBaseW
  have hLoadAE :
      (fun x => F x*coupledWindowBaseReadout Dhat.carrier w.gluing (uTest,z) x)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)]
          fun x => F x*φ.1.toFun x := by
    filter_upwards [ae_restrict_of_ae hBaseImp,hF] with x hx hf
    by_cases hX : x∈W
    · rw [hx hX]
    · rw [hf hX]
      simp
  have hLoad := integral_congr_ae hLoadAE
  rw [hExt] at hEq
  exact ⟨hEq0.1.congr hLoadAE,hEq.trans hLoad⟩

end WeightedCalderon.PhysicalExterior
