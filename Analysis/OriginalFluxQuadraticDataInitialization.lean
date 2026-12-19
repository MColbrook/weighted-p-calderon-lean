module
public import OriginalPairedNoncriticalTensorInitialization
public import OriginalSuperquadraticSmoothQuadraticData
public import OriginalSingularSmoothQuadraticData
/-! Literal flux and smooth quadratic values at ONE given original datum
initialize BOTH original backgrounds and the WHOLE physical DATA.
Only the FIRST original gradient is assumed continuous/noncritical on
the ENTIRE closure. The second solution, true smooth collar, original
Cauchy matching, comparison tensors and full bounded DATA are constructed.
Quadratic equality is required ONLY on compact smooth boundary directions,
whose canonical values are PROVED equal to the paper's original affine or
full critical/finite-energy minima. No DN-map equality, neighbouring-data
responses, local DN germ or all-rough-direction equality is assumed.
Codex AI. Reuses the attributed paired original nonlinear Cauchy/tensor
initialization, actual two-sided quadratic identities, smooth trace density,
real polarization and whole-frontier collar cutoffs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal NNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem exists_original_flux_quadratic_actual_DATA_initialization
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    (γ1 γ2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u1 : X → ℝ) (g1 : X → X)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 g1)
    (ht1 : SameTrace D.carrier p u1 f0 g1 (gradient f0))
    (hg1 : ContinuousOn g1 (closure (D.carrier : Set X)))
    (hNon1 : ∀ x∈closure (D.carrier : Set X),g1 x≠0)
    (hDN0 : nonlinearDN D hn hp γ1 hγ1 (originalSmoothBoundaryDatum D hp f0 hf0) =
      nonlinearDN D hn hp γ2 hγ2 (originalSmoothBoundaryDatum D hp f0 hf0))
    (hQ : ∀ φ : 𝓓((⊤ : Opens X),ℝ),
      nonlinearBoundaryQuadraticValue D hn hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp f0 hf0)
        (originalSmoothBoundaryDatum D hp φ.toFun φ.contDiff) =
      nonlinearBoundaryQuadraticValue D hn hp γ2 hγ2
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
      ∀ hpp : p < 2,
        actualSingularDataForm D hp hpp γ1 (gradient F1) hγ1 ha1 hne1 =
          actualSingularDataForm D hp hpp γ2 (gradient F2) hγ2 ha2 hne2 := by
  have hfMem : MemW1p D.carrier p f0 (gradient f0) :=
    originalSmoothDatumMemW1p D f0 hf0
  obtain ⟨u2,g2,hu2,hNative2,_hEvaluate2⟩ :=
    nonlinearDN_spec D hn hp γ2 hγ2 (originalSmoothBoundaryDatum D hp f0 hf0)
  have ht2 : SameTrace D.carrier p u2 f0 g2 (gradient f0) :=
    (geometricTrace_eq_iff_sameTrace D hu2.2.1 hfMem).mp
      (hNative2.trans (geometricTrace_originalSmoothBoundaryDatum D hp f0 hf0).symm)
  obtain ⟨F1,F2,Ψ2,β,Cu,O1,O,A1,A2,c1,c2,δ,hF1,hF2,hw1,hw2,
      hcF1,hcF2,hβ,hβ1,hDF2,hFace1,hFace2,hG1,hF1u,hF2u,hF1g,hF2g,
      htF1,htF2,hTrF1,hTrF2,hFlux,hN2,hRelative2,hO1,hClosureO1,hN1,
      hO,hΓO,hOO1,hN2O,hδ,hFloor,hΨ,hΨc,hΨEq,hΨGrad,hΨNon,
      hA1,hA2,hAM1,hAM2,hc1,hc2,hEll1,hEll2⟩ :=
    exists_original_paired_nonlinear_cauchy_tensor_initialization
      D hn hp γ1 γ2 hγ1 hγ2 f0 hf0 u1 u2 g1 g2
        hu1 hu2 ht1 ht2 hg1 hNon1 hDN0
  have ha1 : ContinuousOn (gradient F1) (closure (D.carrier : Set X)) :=
    (actual_gradient_continuous_of_C1 F1 (hF1.of_le (by simp))).continuousOn
  have ha2 : ContinuousOn (gradient F2) (closure (D.carrier : Set X)) :=
    (actual_gradient_continuous_of_C1 F2 hF2).continuousOn
  have hne1 : ∀ x∈frontier (D.carrier : Set X),gradient F1 x≠0 :=
    fun x hx => hN1 x (hClosureO1 (frontier_subset_closure hx))
  obtain ⟨χ0,hχ0,hχc,hχO,hχone,hχwindow,hχId⟩ :=
    exists_whole_boundary_collar_cutoff D O hO hΓO (gradient F1) δ
      (fun x hx => (hFloor x hx).1)
  let χ : 𝓓((⊤ : Opens X),ℝ) := ⟨χ0,hχ0,hχc,subset_univ _⟩
  refine ⟨F1,F2,Ψ2,β,Cu,O1,O,A1,A2,c1,c2,δ,χ,hF1,hF2,hw1,hw2,
    ha1,ha2,hne1,hN2,hfMem,hcF1,hcF2,hβ,hβ1,hDF2,hFace1,hFace2,hG1,hF1u,hF1g,
    htF1,htF2,hTrF1,hTrF2,hFlux,hRelative2,hO1,hClosureO1,hN1,
    hO,hΓO,hOO1,hN2O,hδ,hFloor,hΨ,hΨc,hΨEq,hΨGrad,hΨNon,hA1,hA2,
    hAM1,hAM2,hc1,hc2,hEll1,hEll2,hχO,hχone,hχId,?_,?_⟩
  · intro hpp
    exact actualSuperquadraticDataForm_eq_of_smooth_quadratic_values
      D hn hpp hγ1 hγ2 hw1 hw2 ha1 ha2
        (originalSmoothBoundaryDatum D hp f0 hf0) hTrF1 hTrF2 hQ
  · intro hpp
    exact actualSingularDataForm_eq_of_smooth_quadratic_values
      D hn hp hpp hγ1 hγ2 hw1 hw2 ha1 ha2 hne1 hN2
        (originalSmoothBoundaryDatum D hp f0 hf0) hTrF1 hTrF2
        O δ δ hδ hδ (fun x hx => (hFloor x hx).1)
          (fun x hx => (hFloor x hx).2) χ hχO hχone hQ

end WeightedCalderon.CriticalRegularity
