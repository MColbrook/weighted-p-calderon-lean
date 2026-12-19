module
public import ActualSingularSmoothDataBridge
public import OriginalSmoothBoundaryDatum
public import LocalNonlinearDNEnergyVariation
public import SmoothWeightGlobalExtension
/-! Actual local affine-line DN measurements of ONLY genuine smooth collar
directions give equality of the FULL singular DATA. All real gradient bounds,
regular windows, native trace and Lp identifications are constructed.
The original full weak solutions, same base trace and actual collar are retained.
No Q equality or numerical/variation certificate is supplied.
Codex AI; attributed true smooth gradients, native Lp/exponent readout,
original two-sided singular variation and compact-trace density reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
open Set Filter MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.CriticalRegularity
open scoped ContDiff ENNReal Sobolev Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem physical_compact_smooth_gradientLp_eq_original
    (D : SmoothBoundedDomain (m+1)) (hp2 : p < 2)
    (ψ : 𝓓((⊤ : Opens X),ℝ)) :
    physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D ψ)) =
      (originalSmoothDatumMemW1p (p := p) D ψ.toFun ψ.contDiff).gradient_memLp.toLp
        (gradient ψ.toFun) := by
  apply Lp.ext
  filter_upwards [
    coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D ψ)),
    compactBoundaryLift_gradient_ae D ψ,
    (originalSmoothDatumMemW1p (p := p) D ψ.toFun ψ.contDiff).gradient_memLp.coeFn_toLp]
      with x hPhysical hGradient hOriginal
  exact hPhysical.trans (hGradient.trans hOriginal.symm)

theorem actualSingularDataForm_eq_of_smooth_affine_line_nonlinearDN_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p) (hp2 : p < 2)
    {γ1 γ2 u1 u2 : X → ℝ} {a1 a2 : X → X}
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 a1)
    (hu2 : IsWeakSolution D.carrier p γ2 u2 a2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set X)))
    (hne1 : ∀ x∈frontier (D.carrier : Set X),a1 x≠0)
    (hne2 : ∀ x∈frontier (D.carrier : Set X),a2 x≠0)
    (F : BoundaryData D p)
    (hTrace1 : geometricTrace D hu1.2.1=boundaryValue D F)
    (hTrace2 : geometricTrace D hu2.2.1=boundaryValue D F)
    (O : Set X) (δ1 δ2 : ℝ) (hδ1 : 0 < δ1) (hδ2 : 0 < δ2)
    (hReg1 : ∀ x∈(D.carrier : Set X)∩O,δ1≤‖a1 x‖)
    (hReg2 : ∀ x∈(D.carrier : Set X)∩O,δ2≤‖a2 x‖)
    (χ : 𝓓((⊤ : Opens X),ℝ)) (hχO : tsupport χ.toFun⊆O)
    (hone : ∀ x∈frontier (D.carrier : Set X),χ.toFun x=1)
    (hDN : ∀ φ : 𝓓((⊤ : Opens X),ℝ),∀ᶠ t : ℝ in 𝓝 0,
      nonlinearDN D hn hp γ1 hγ1
          (F+t • originalSmoothBoundaryDatum D hp (TestFunction.mul χ φ).toFun
            (TestFunction.mul χ φ).contDiff) =
        nonlinearDN D hn hp γ2 hγ2
          (F+t • originalSmoothBoundaryDatum D hp (TestFunction.mul χ φ).toFun
            (TestFunction.mul χ φ).contDiff)) :
    actualSingularDataForm D hp hp2 γ1 a1 hγ1 ha1 hne1 =
      actualSingularDataForm D hp hp2 γ2 a2 hγ2 ha2 hne2 := by
  apply actualSingularDataForm_eq_of_smooth_collar_minima D hp hp2
    hγ1 hγ2 hu1 hu2 ha1 ha2 hne1 hne2 O δ1 δ2 hδ1 hδ2 hReg1 hReg2 χ hχO hone
  intro φ
  let ψ := TestFunction.mul χ φ
  let hH := originalSmoothDatumMemW1p (p := p) D ψ.toFun ψ.contDiff
  have hNative := geometricTrace_originalSmoothBoundaryDatum D hp ψ.toFun ψ.contDiff
  obtain ⟨B,K,hB,hK,hBounds⟩ :=
    smooth_compact_scalar_and_gradient_bounds ψ.toFun ψ.contDiff ψ.hasCompactSupport
  have hBound : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      ‖gradient ψ.toFun x‖≤K+1 :=
    Filter.Eventually.of_forall (fun x => (hBounds x).2.trans (by linarith))
  have hSupport : tsupport ψ.toFun⊆O := tsupport_mul_subset_left.trans hχO
  have hZero : ∀ x,x∉O → gradient ψ.toFun x=0 := by
    intro x hx
    rw [gradient,fderiv_of_notMem_tsupport ℝ (fun hs => hx (hSupport hs)),map_zero]
  have hWindow1 : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      gradient ψ.toFun x=0 ∨ δ1≤‖a1 x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    by_cases hxO : x∈O
    · exact Or.inr (hReg1 x ⟨hx,hxO⟩)
    · exact Or.inl (hZero x hxO)
  have hWindow2 : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      gradient ψ.toFun x=0 ∨ δ2≤‖a2 x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    by_cases hxO : x∈O
    · exact Or.inr (hReg2 x ⟨hx,hxO⟩)
    · exact Or.inl (hZero x hxO)
  have hCost := singularReducedQuadraticCost_eq_of_eventual_affine_line_nonlinearDN_eq
    D hn hp hp2 hγ1 hγ2 hu1 hu2 hH F
      (originalSmoothBoundaryDatum D hp ψ.toFun ψ.contDiff)
      hTrace1 hTrace2 hNative δ1 δ2 (K+1) hδ1 hδ2 (by linarith)
      hBound hWindow1 hWindow2 (hDN φ)
  rw [←physical_compact_smooth_gradientLp_eq_original D hp2 ψ] at hCost
  exact hCost

theorem actualSingularDataForm_eq_of_nonlinearDN_map_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p) (hp2 : p < 2)
    {γ1 γ2 u1 u2 : X → ℝ} {a1 a2 : X → X}
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 a1)
    (hu2 : IsWeakSolution D.carrier p γ2 u2 a2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set X)))
    (hne1 : ∀ x∈frontier (D.carrier : Set X),a1 x≠0)
    (hne2 : ∀ x∈frontier (D.carrier : Set X),a2 x≠0)
    (F : BoundaryData D p)
    (hTrace1 : geometricTrace D hu1.2.1=boundaryValue D F)
    (hTrace2 : geometricTrace D hu2.2.1=boundaryValue D F)
    (O : Set X) (δ1 δ2 : ℝ) (hδ1 : 0 < δ1) (hδ2 : 0 < δ2)
    (hReg1 : ∀ x∈(D.carrier : Set X)∩O,δ1≤‖a1 x‖)
    (hReg2 : ∀ x∈(D.carrier : Set X)∩O,δ2≤‖a2 x‖)
    (χ : 𝓓((⊤ : Opens X),ℝ)) (hχO : tsupport χ.toFun⊆O)
    (hone : ∀ x∈frontier (D.carrier : Set X),χ.toFun x=1)
    (hDN : nonlinearDN D hn hp γ1 hγ1=nonlinearDN D hn hp γ2 hγ2) :
    actualSingularDataForm D hp hp2 γ1 a1 hγ1 ha1 hne1 =
      actualSingularDataForm D hp hp2 γ2 a2 hγ2 ha2 hne2 := by
  apply actualSingularDataForm_eq_of_smooth_affine_line_nonlinearDN_eq
    D hn hp hp2 hγ1 hγ2 hu1 hu2 ha1 ha2 hne1 hne2 F hTrace1 hTrace2
      O δ1 δ2 hδ1 hδ2 hReg1 hReg2 χ hχO hone
  intro φ
  exact Filter.Eventually.of_forall (fun t => congrFun hDN _)

end WeightedCalderon.SingularSource
