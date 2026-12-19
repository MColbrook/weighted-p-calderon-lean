module
public import OriginalFluxQuadraticDataInitialization
public import ActualOriginalSmoothCollarModel
public import ActualSuperquadraticDataOriginalBoundaryEquality
public import ActualSingularDataOriginalBoundaryEquality
/-! Original flux and smooth quadratic values at ONE given datum imply
local ORIGINAL scalar and weight equality at EVERY original frontier point.
Only the FIRST original weak gradient is continuous/nonzero on the ENTIRE
closure. Both original states, actual DATA, true collar tensors and scalar
model, normal/exterior source construction and physical Green gauge are
constructed. The ENTIRE same paired initialization is retained.
The canonical quadratic value is PROVED equal to the paper's original
weighted affine or full singular constrained minimum. There is no whole
DN-map equality, local DN germ or equality at neighbouring data.
Codex AI. Adapts the separately reviewed local-germ composer of
Codex AI and original inverse composer of
Codex AI, with their genuine DATA/Green/gauge branches,
and attributed original paired Cauchy/tensor and smooth trace proofs.
This leaf gives boundary-local agreement, not global interior uniqueness. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem exists_original_flux_quadratic_DATA_local_boundary_agreement
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1) (hp : 1 < p) (hpne : p≠2)
    (γ1 γ2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u1 : X → ℝ) (g1 : X → X)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 g1)
    (ht1 : SameTrace D.carrier p u1 f0 g1 (gradient f0))
    (hg1 : ContinuousOn g1 (closure (D.carrier : Set X)))
    (hNon1 : ∀ x∈closure (D.carrier : Set X),g1 x≠0)
    (hDN0 : nonlinearDN D (by omega) hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp f0 hf0) =
      nonlinearDN D (by omega) hp γ2 hγ2 (originalSmoothBoundaryDatum D hp f0 hf0))
    (hQ : ∀ φ : 𝓓((⊤ : Opens X),ℝ),
      nonlinearBoundaryQuadraticValue D (by omega) hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp f0 hf0)
        (originalSmoothBoundaryDatum D hp φ.toFun φ.contDiff) =
      nonlinearBoundaryQuadraticValue D (by omega) hp γ2 hγ2
        (originalSmoothBoundaryDatum D hp f0 hf0)
        (originalSmoothBoundaryDatum D hp φ.toFun φ.contDiff)) :
    ∃ (F1 F2 Ψ2 : X → ℝ) (β Cu : NNReal) (O1 O : Set X)
      (A1 A2 : CalderonN.MetricField (m+1)) (c1 c2 δ : ℝ)
      (χ : 𝓓((⊤ : Opens X),ℝ))
      (hF1 : ContDiff ℝ ∞ F1) (hF2 : ContDiff ℝ 1 F2)
      (hweak1 : IsWeakSolution D.carrier p γ1 F1 (gradient F1))
      (hweak2 : IsWeakSolution D.carrier p γ2 F2 (gradient F2))
      (ha1 : ContinuousOn (gradient F1) (closure (D.carrier : Set X)))
      (ha2 : ContinuousOn (gradient F2) (closure (D.carrier : Set X)))
      (hne1 : ∀ x∈frontier (D.carrier : Set X),gradient F1 x≠0)
      (hne2 : ∀ x∈frontier (D.carrier : Set X),gradient F2 x≠0),
      MemW1p D.carrier p f0 (gradient f0) ∧
      HasCompactSupport F1 ∧ HasCompactSupport F2 ∧
      0<β ∧ β<1 ∧ HolderWith Cu β (fderiv ℝ F2) ∧
      EqOn F1 f0 (frontier (D.carrier : Set X)) ∧
      EqOn F2 f0 (frontier (D.carrier : Set X)) ∧
      EqOn (gradient F1) g1 (closure (D.carrier : Set X)) ∧
      F1=ᵐ[domainMeasure D.carrier]u1 ∧
      gradient F1=ᵐ[domainMeasure D.carrier]g1 ∧
      SameTrace D.carrier p F1 f0 (gradient F1) (gradient f0) ∧
      SameTrace D.carrier p F2 f0 (gradient F2) (gradient f0) ∧
      geometricTrace D hweak1.2.1 =
        boundaryValue D (originalSmoothBoundaryDatum D hp f0 hf0) ∧
      geometricTrace D hweak2.2.1 =
        boundaryValue D (originalSmoothBoundaryDatum D hp f0 hf0) ∧
      EqOn (originalNonlinearNormalFlux D p γ1 F1)
        (originalNonlinearNormalFlux D p γ2 F2) (frontier (D.carrier : Set X)) ∧
      ContDiffOn ℝ ∞ F2 (closure (D.carrier : Set X)∩{x | gradient F2 x≠0}) ∧
      IsOpen O1 ∧ closure (D.carrier : Set X)⊆O1 ∧
      (∀ x∈O1,gradient F1 x≠0) ∧
      IsOpen O ∧ frontier (D.carrier : Set X)⊆O ∧ O⊆O1 ∧
      (∀ x∈O,gradient F2 x≠0) ∧
      0<δ ∧
      (∀ x∈(D.carrier : Set X)∩O,δ≤‖gradient F1 x‖ ∧ δ≤‖gradient F2 x‖) ∧
      ContDiff ℝ ∞ Ψ2 ∧ HasCompactSupport Ψ2 ∧
      EqOn Ψ2 F2 (closure (D.carrier : Set X)∩O) ∧
      EqOn (gradient Ψ2) (gradient F2) (closure (D.carrier : Set X)∩O) ∧
      (∀ x∈O,gradient Ψ2 x≠0) ∧
      CalderonN.SmoothMetric univ A1 ∧ CalderonN.SmoothMetric univ A2 ∧
      EqOn A1 (linearizedConductivity p γ1 (gradient F1))
        (closure (D.carrier : Set X)) ∧
      EqOn A2 (linearizedConductivity p γ2 (gradient F2))
        (closure (D.carrier : Set X)∩O) ∧
      0<c1 ∧ 0<c2 ∧
      (∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A1 x) c1) ∧
      (∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A2 x) c2) ∧
      tsupport χ.toFun⊆O ∧
      (∀ x∈frontier (D.carrier : Set X),χ.toFun x=1) ∧
      physicalBoundaryCutoff D χ.toFun χ.contDiff χ.hasCompactSupport =
        ContinuousLinearMap.id ℝ (BoundaryData D 2) ∧
      (∀ hpp : 2 < p,
        actualSuperquadraticDataForm D hpp γ1 (gradient F1) hγ1 ha1 =
          actualSuperquadraticDataForm D hpp γ2 (gradient F2) hγ2 ha2) ∧
      (∀ hpp : p < 2,
        actualSingularDataForm D hp hpp γ1 (gradient F1) hγ1 ha1 hne1 =
          actualSingularDataForm D hp hpp γ2 (gradient F2) hγ2 ha2 hne2) ∧
      ∀ P∈frontier (D.carrier : Set X),∃ V : Set X,
        IsOpen V ∧ P∈V ∧ V⊆O ∧ IsConnected (V∩(D.carrier : Set X)) ∧
        EqOn F1 F2 (V∩(D.carrier : Set X)) ∧
        EqOn γ1 γ2 (V∩(D.carrier : Set X)) := by
  obtain ⟨F1,F2,Ψ2,β,Cu,O1,O,A1,A2,c1,c2,δ,χ,
    hF1,hF2,hw1,hw2,ha1,ha2,hne1,hne2,H⟩ :=
    exists_original_flux_quadratic_actual_DATA_initialization
      D (by omega) hp γ1 γ2 hγ1 hγ2 f0 hf0 u1 g1 hu1 ht1 hg1 hNon1
        hDN0 hQ
  obtain ⟨hfMem,hcF1,hcF2,hβ,hβ1,hDF2,hFace1,hFace2,hG1,hF1u,hF1g,
    htF1,htF2,hTrF1,hTrF2,hFlux,hRelative2,H⟩ := H
  obtain ⟨hO1,hClosureO1,hN1,hO,hΓO,hOO1,hN2O,hδ,hFloor,
    hΨ,hΨc,hΨEq,hΨGrad,hΨNon,hA1,hA2,hAM1,hAM2,
    hc1,hc2,hEll1,hEll2,hχO,hχone,hχId,hDataSuper,hDataSing⟩ := H
  obtain ⟨U,hU,hΓU,hUO,hγ1U,hγ2U,hγ1pos,hγ2pos⟩ :=
    exists_original_positive_smooth_common_collar_room D γ1 γ2 hγ1 hγ2 O hO hΓO
  have hRead1 : EqOn (gradient F1) (gradient F1) (U∩(D.carrier : Set X)) :=
    fun _ _ => rfl
  have hRead2 : EqOn (gradient Ψ2) (gradient F2) (U∩(D.carrier : Set X)) :=
    fun x hx => hΨGrad ⟨subset_closure hx.2,hUO hx.1⟩
  have hMatch1 : EqOn A1
      (fun x i j => LinearizedLocal.coefficient p γ1 (gradient F1) i j x)
      ((D.carrier : Set X)∩U) :=
    fun _ hx => hAM1 (subset_closure hx.1)
  have hMatch2 : EqOn A2
      (fun x i j => LinearizedLocal.coefficient p γ2 (gradient F2) i j x)
      ((D.carrier : Set X)∩U) :=
    fun _ hx => hAM2 ⟨subset_closure hx.1,hUO hx.2⟩
  have hTest1 (φ : SmoothTest ⟨U∩(D.carrier : Set X),hU.inter D.carrier.isOpen⟩) :
      (∫ x : X,⟪flux p (γ1 x) (gradient F1 x),gradient (φ : X→ℝ) x⟫_ℝ)=0 :=
    actual_original_collar_model_compact_test_equation
      D γ1 F1 F1 (gradient F1) hw1 U hU (fun _ _ => rfl) φ
  have hTest2 (φ : SmoothTest ⟨U∩(D.carrier : Set X),hU.inter D.carrier.isOpen⟩) :
      (∫ x : X,⟪flux p (γ2 x) (gradient Ψ2 x),gradient (φ : X→ℝ) x⟫_ℝ)=0 :=
    actual_original_collar_model_compact_test_equation
      D γ2 F2 Ψ2 (gradient F2) hw2 U hU
        (fun x hx => hRead2 ⟨hx.2,hx.1⟩) φ
  obtain ⟨hModelValue,hModelGradient,hModelFlux⟩ :=
    actual_original_collar_model_cauchy_readout D γ2 F2 Ψ2 O hΨEq hΨGrad
  have hDir : EqOn F1 Ψ2 (U∩frontier (D.carrier : Set X)) := by
    intro x hx
    exact (hFace1 hx.2).trans
      ((hFace2 hx.2).symm.trans (hModelValue ⟨hUO hx.1,hx.2⟩).symm)
  have hFluxModel : EqOn (originalNonlinearNormalFlux D p γ1 F1)
      (originalNonlinearNormalFlux D p γ2 Ψ2) (U∩frontier (D.carrier : Set X)) :=
    fun _ hx => (hFlux hx.2).trans (hModelFlux ⟨hUO hx.1,hx.2⟩).symm
  have hN1U : ∀ x∈U,gradient F1 x≠0 := fun x hx => hN1 x (hOO1 (hUO hx))
  have hN2U : ∀ x∈U,gradient Ψ2 x≠0 := fun x hx => hΨNon x (hUO hx)
  have hLocal : ∀ P∈frontier (D.carrier : Set X),∃ V : Set X,
      IsOpen V ∧ P∈V ∧ V⊆U ∧ IsConnected (V∩(D.carrier : Set X)) ∧
      EqOn F1 Ψ2 (V∩(D.carrier : Set X)) ∧ EqOn γ1 γ2 (V∩(D.carrier : Set X)) := by
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · exact PhysicalExterior.exists_actual_singular_DATA_local_original_agreement
        D hn hp hlt γ1 γ2 (gradient F1) (gradient F2) hγ1 hγ2 ha1 ha2 hne1 hne2
        (hDataSing hlt) U hU hΓU A1 A2 hA1 hA2 hMatch1 hMatch2 F1 Ψ2
        hγ1U hγ2U hF1.contDiffOn hΨ.contDiffOn hγ1pos hγ2pos hN1U hN2U
        hRead1 hRead2 hTest1 hTest2 hDir hFluxModel
    · exact PhysicalExterior.exists_actual_superquadratic_DATA_local_original_agreement
        D hn hgt γ1 γ2 (gradient F1) (gradient F2) hγ1 hγ2 ha1 ha2 hne1 hne2
        (hDataSuper hgt) U hU hΓU A1 A2 hA1 hA2 hMatch1 hMatch2 F1 Ψ2
        hγ1U hγ2U hF1.contDiffOn hΨ.contDiffOn hγ1pos hγ2pos hN1U hN2U
        hRead1 hRead2 hTest1 hTest2 hDir hFluxModel
  refine ⟨F1,F2,Ψ2,β,Cu,O1,O,A1,A2,c1,c2,δ,χ,
    hF1,hF2,hw1,hw2,ha1,ha2,hne1,hne2,
    hfMem,hcF1,hcF2,hβ,hβ1,hDF2,hFace1,hFace2,hG1,hF1u,hF1g,
    htF1,htF2,hTrF1,hTrF2,hFlux,hRelative2,
    hO1,hClosureO1,hN1,hO,hΓO,hOO1,hN2O,hδ,hFloor,
    hΨ,hΨc,hΨEq,hΨGrad,hΨNon,hA1,hA2,hAM1,hAM2,
    hc1,hc2,hEll1,hEll2,hχO,hχone,hχId,hDataSuper,hDataSing,?_⟩
  intro P hP
  obtain ⟨V,hV,hPV,hVU,hConn,hEqual,hGamma⟩ := hLocal P hP
  refine ⟨V,hV,hPV,hVU.trans hUO,hConn,?_,hGamma⟩
  intro x hx
  exact (hEqual hx).trans (hΨEq ⟨subset_closure hx.2,hUO (hVU hx.1)⟩)

end WeightedCalderon.CriticalRegularity
