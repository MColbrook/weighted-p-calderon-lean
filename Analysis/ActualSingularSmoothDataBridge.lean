module
public import ActualSingularDataForm
public import SingularSmoothCollarLiftMinimum
public import CompactBoundaryTraceDensity
public import DensePhysicalTestPolarization
public import PhysicalBoundaryFormNumericalIndependence
/-! ONLY real smooth collar minima determine the whole actual singular DATA.
The paper's literal reduced quadratic cost (full critical/finite-energy
correction space) is read on the SAME genuine compact smooth collar lift.
A cutoff equal to one on the entire frontier preserves every smooth trace;
actual compact-trace density and polarization determine all physical H1/2.
No whole rough-direction equality or missing admissibility certificate is input.
Codex AI; attributed actual singular H01 minima, lift independence,
whole-frontier cutoff invariance, physical product trace and density reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.HilbertBoundary
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem actualSingularDataForm_eq_singularPhysicalDNForm
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    {γ u : X → ℝ} {a : X → X}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u a)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (hne : ∀ x∈frontier (D.carrier : Set X),a x≠0)
    (δ : ℝ) (hδ : 0 < δ) (χ : 𝓓((⊤ : Opens X),ℝ))
    (hWindow : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      x∈tsupport χ.toFun → δ≤‖a x‖)
    (hone : ∀ x∈frontier (D.carrier : Set X),χ.toFun x=1) :
    actualSingularDataForm D hp hp2 γ a hγ ha hne =
      singularPhysicalDNForm D hp hp2 hγ hu δ hδ
        χ.toFun χ.contDiff χ.hasCompactSupport :=
  actualSingularDataForm_eq_regular D hp hp2 γ a hγ ha hne δ hδ χ hWindow hone

theorem actualSingularDataForm_self_compact_smooth_collar_minimum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    {γ u : X → ℝ} {a : X → X}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u a)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (hne : ∀ x∈frontier (D.carrier : Set X),a x≠0)
    (O : Set X) (δ : ℝ) (hδ : 0 < δ)
    (hReg : ∀ x∈(D.carrier : Set X)∩O,δ≤‖a x‖)
    (χ : 𝓓((⊤ : Opens X),ℝ)) (hχO : tsupport χ.toFun⊆O)
    (hone : ∀ x∈frontier (D.carrier : Set X),χ.toFun x=1)
    (φ : 𝓓((⊤ : Opens X),ℝ)) :
    actualSingularDataForm D hp hp2 γ a hγ ha hne
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ)) =
      SingularRecovery.reducedQuadraticCost γ a
        (physicalLpOfL2 D hp2
          (wkpGradientCLM (compactBoundaryLift D (TestFunction.mul χ φ)))) := by
  have hWindow : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      x∈tsupport χ.toFun → δ≤‖a x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hχx
    exact hReg x ⟨hx,hχO hχx⟩
  rw [actualSingularDataForm_eq_singularPhysicalDNForm
    D hp hp2 hγ hu ha hne δ hδ χ hWindow hone]
  have hSupport : tsupport (TestFunction.mul χ φ).toFun⊆O :=
    tsupport_mul_subset_left.trans hχO
  have hTrace : physicalTraceTwo D (compactBoundaryLift D (TestFunction.mul χ φ)) =
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ.toFun χ.contDiff
        χ.hasCompactSupport (physicalFractionalTraceTwo D (compactBoundaryLift D φ))) := by
    rw [physicalBoundaryCutoff_fractional_lift_product,
      physicalBoundaryValueTwo_fractionalTraceTwo]
  exact singular_patch_smooth_lift_self_eq_minimum
    D hp hp2 hγ hu O δ hδ hReg χ.toFun χ.contDiff χ.hasCompactSupport hχO
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (TestFunction.mul χ φ) hSupport hTrace

theorem actualSingularDataForm_eq_of_smooth_collar_minima
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    {γ1 γ2 u1 u2 : X → ℝ} {a1 a2 : X → X}
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 a1)
    (hu2 : IsWeakSolution D.carrier p γ2 u2 a2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set X)))
    (hne1 : ∀ x∈frontier (D.carrier : Set X),a1 x≠0)
    (hne2 : ∀ x∈frontier (D.carrier : Set X),a2 x≠0)
    (O : Set X) (δ1 δ2 : ℝ) (hδ1 : 0 < δ1) (hδ2 : 0 < δ2)
    (hReg1 : ∀ x∈(D.carrier : Set X)∩O,δ1≤‖a1 x‖)
    (hReg2 : ∀ x∈(D.carrier : Set X)∩O,δ2≤‖a2 x‖)
    (χ : 𝓓((⊤ : Opens X),ℝ)) (hχO : tsupport χ.toFun⊆O)
    (hone : ∀ x∈frontier (D.carrier : Set X),χ.toFun x=1)
    (hQ : ∀ φ : 𝓓((⊤ : Opens X),ℝ),
      SingularRecovery.reducedQuadraticCost γ1 a1 (physicalLpOfL2 D hp2
        (wkpGradientCLM (compactBoundaryLift D (TestFunction.mul χ φ)))) =
      SingularRecovery.reducedQuadraticCost γ2 a2 (physicalLpOfL2 D hp2
        (wkpGradientCLM (compactBoundaryLift D (TestFunction.mul χ φ))))) :
    actualSingularDataForm D hp hp2 γ1 a1 hγ1 ha1 hne1 =
      actualSingularDataForm D hp hp2 γ2 a2 hγ2 ha2 hne2 := by
  have hWindow1 : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      x∈tsupport χ.toFun → δ1≤‖a1 x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hχx
    exact hReg1 x ⟨hx,hχO hχx⟩
  have hWindow2 : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      x∈tsupport χ.toFun → δ2≤‖a2 x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hχx
    exact hReg2 x ⟨hx,hχO hχx⟩
  have hData1 := actualSingularDataForm_eq_singularPhysicalDNForm
    D hp hp2 hγ1 hu1 ha1 hne1 δ1 hδ1 χ hWindow1 hone
  have hData2 := actualSingularDataForm_eq_singularPhysicalDNForm
    D hp hp2 hγ2 hu2 ha2 hne2 δ2 hδ2 χ hWindow2 hone
  apply eq_of_symmetric_diagonal_eq_on_arbitrary_denseRange
    (actualSingularDataForm D hp hp2 γ1 a1 hγ1 ha1 hne1)
    (actualSingularDataForm D hp hp2 γ2 a2 hγ2 ha2 hne2)
    (by
      rw [hData1]
      exact regularPhysicalBoundaryForm_symmetric D hp hp2 _ δ1 _ hδ1 γ1 a1 _ _ _ _ χ.toFun χ.contDiff χ.hasCompactSupport)
    (by
      rw [hData2]
      exact regularPhysicalBoundaryForm_symmetric D hp hp2 _ δ2 _ hδ2 γ2 a2 _ _ _ _ χ.toFun χ.contDiff χ.hasCompactSupport)
    (fun φ => physicalFractionalTraceTwo D (compactBoundaryLift D φ))
    (denseRange_compactBoundaryFractionalTrace D)
  intro φ
  exact (actualSingularDataForm_self_compact_smooth_collar_minimum
    D hp hp2 hγ1 hu1 ha1 hne1 O δ1 hδ1 hReg1 χ hχO hone φ).trans
      ((hQ φ).trans (actualSingularDataForm_self_compact_smooth_collar_minimum
        D hp hp2 hγ2 hu2 ha2 hne2 O δ2 hδ2 hReg2 χ hχO hone φ).symm)

end WeightedCalderon.SingularSource
