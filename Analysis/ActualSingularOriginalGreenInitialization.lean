module
public import ActualSingularOriginalComponentCommonGreenContact
public import ActualCommonMetricExteriorInitialization
public import ActualOriginalLocalAgreementComponentInitialization
/-! Actual original singular DATA and EVERY-frontier local agreement construct
the genuine common geometry, symmetric coercive exterior form, true second
component/contact and SAME selected coupled Green pair, with both ORIGINAL
metric germs on the entire component. No geometry, Green or potential
certificate is supplied. Codex AI adapts the separately AI-reviewed
natural superquadratic geometry composer of Codex AI and
reuses the singular original-contact extraction of Codex AI.
All full critical/finite-original-energy source statements remain in the
attributed stronger paired ancestor; the metric/contact outputs suffice
for the separate bare-Green continuation theorem. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SingularSource WeightedCalderon.ConductivityMetric
open WeightedCalderon.CriticalRegularity WeightedCalderon.Accessibility
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
local notation "X" => Space (m+1)

theorem exists_actual_singular_original_green_initialization
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 1<p) (hp2 : p<2)
    (γ1 γ2 F1 F2 : X→ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hF1 : ContDiff ℝ 1 F1) (hF2 : ContDiff ℝ 1 F2)
    (ha1 : ContinuousOn (gradient F1) (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn (gradient F2) (closure (D.carrier : Set X)))
    (hweak1 : IsWeakSolution D.carrier p γ1 F1 (gradient F1))
    (hRelative1 : ContDiffOn ℝ ∞ F1
      (closure (D.carrier : Set X)∩{x | gradient F1 x≠0}))
    (hweak2 : IsWeakSolution D.carrier p γ2 F2 (gradient F2))
    (hRelative2 : ContDiffOn ℝ ∞ F2
      (closure (D.carrier : Set X)∩{x | gradient F2 x≠0}))
    (hNon1 : ∀ x∈closure (D.carrier : Set X),gradient F1 x≠0)
    (Oc : Set X) (hOc : IsOpen Oc)
    (hΓOc : frontier (D.carrier : Set X)⊆Oc)
    (hNon2Oc : ∀ x∈Oc,gradient F2 x≠0)
    (A1 : MetricField (m+1)) (hA1 : SmoothMetric univ A1)
    (hAM1 : EqOn A1 (linearizedConductivity p γ1 (gradient F1))
      (closure (D.carrier : Set X)))
    (hData : actualSingularDataForm D hp hp2 γ1 (gradient F1) hγ1 ha1
        (fun x hx => hNon1 x (frontier_subset_closure hx)) =
      actualSingularDataForm D hp hp2 γ2 (gradient F2) hγ2 ha2
        (fun x hx => hNon2Oc x (hΓOc hx)))
    (hLocal : ∀ P∈frontier (D.carrier : Set X),∃ V : Set X,
      IsOpen V ∧ P∈V ∧ V⊆Oc ∧ IsConnected (V∩(D.carrier : Set X)) ∧
      EqOn F1 F2 (V∩(D.carrier : Set X)) ∧ EqOn γ1 γ2 (V∩(D.carrier : Set X))) :
    let g0 := conductivityMetricField A1
    ∃ (Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
      (N : Set X) (P seed : X) (H1 H2 : X×X→ℝ),
      closure (D.carrier : Set X)⊆Dhat.carrier ∧
      (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X) ∧
      (O : Set X)⊆Oc ∧ IsOpen N ∧ frontier (D.carrier : Set X)⊆N ∧ N⊆Oc ∧
      P∈frontier (D.carrier : Set X) ∧ seed∈D.carrier ∧ gradient F2 seed≠0 ∧
      P∈N ∧ P∈closure (O : Set X) ∧
      P∈closure (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed) ∧
      SmoothMetric N g0 ∧ GreenGerm N g0 H1 ∧ GreenGerm N g0 H2 ∧
      GreenGerm (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)
        (linearizedMetric p γ1 (gradient F1)) H1 ∧
      GreenGerm (connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)
        (linearizedMetric p γ2 (gradient F2)) H2 ∧
      EqOn H1 H2 (OffDiagonal ((O : Set X)∩N)) ∧
      EqOn γ1 γ2 ((D.carrier : Set X)∩N) ∧ EqOn F1 F2 ((D.carrier : Set X)∩N) := by
  classical
  dsimp only
  let g0 := conductivityMetricField A1
  obtain ⟨hg0,_hDiv0,_hMetric1,N1,hN1,hΓN1,hN1Oc,hWeight1,hScalar1,
      _hGradient1,_hMatch1,hMatch2,_hMetric2⟩ :=
    exists_actual_common_original_conductivity_collar_of_local_agreement
      D hn p γ1 γ2 F1 F2 hγ1 hγ2 hF1 hF2 Oc A1 hA1 hAM1 hLocal
  obtain ⟨P,W,seed,hP,_hPOc,_hW,_hPW,hWO,_hConn,_hValueW,_hCoeffW,hSeedW,H⟩ :=
    exists_actual_original_local_agreement_component_and_source_cap
      D F1 F2 γ1 γ2 hF2 Oc hOc hΓOc hNon2Oc hLocal
  dsimp only at H
  obtain ⟨_hC,_hCConn,_hSeedC,_hCS,_hWC,hPC,_hRest⟩ := H
  have hNonSeed : gradient F2 seed≠0 := hNon2Oc seed (hWO hSeedW.1)
  obtain ⟨Dhat,O,BO,_hCharts,_hSymCharts,hClosure,_hDhatSub,hExterior,hFront,
      hON1,hContact,_hOb,_hSmoothO,bE,_α,hBE,_hEll,_hSym,hB,hBsym,_hIntegral⟩ :=
    exists_actual_common_metric_exterior_initialization D g0 hg0 N1 hN1 hΓN1
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X) := BO
  let N0 := N1∩(Dhat.carrier : Set X)
  have hN0 : IsOpen N0 := hN1.inter Dhat.carrier.isOpen
  have hΓN0 : frontier (D.carrier : Set X)⊆N0 :=
    fun x hx => ⟨hΓN1 hx,hClosure (frontier_subset_closure hx)⟩
  have hM2 : EqOn A1 (linearizedConductivity p γ2 (gradient F2))
      ((D.carrier : Set X)∩N0) :=
    fun x hx => hMatch2 ⟨subset_closure hx.1,hx.2.1⟩
  obtain ⟨N,H1,H2,hN,hΓN,hNN0,hgN,hPN,hPE,hG1N,hG2N,hG1C,hG2C,hGreenEq⟩ :=
    exists_actual_singular_original_component_common_green_contact
      D Dhat O hn hp hp2 hClosure hExterior hFront hContact γ1 γ2 F1 F2
        hγ1 hγ2 hF1 hF2 ha1 ha2 hweak1 hRelative1 hweak2 hRelative2 hNon1
        (fun x hx => hNon2Oc x (hΓOc hx)) hData A1 hA1 hAM1
        N0 hN0 hΓN0 inter_subset_right hM2 bE hB hBsym hBE
        P hP seed hSeedW.2 hNonSeed hPC
  refine ⟨Dhat,O,N,P,seed,H1,H2,hClosure,hExterior,hON1.trans hN1Oc,
    hN,hΓN,(hNN0.trans inter_subset_left).trans hN1Oc,hP,hSeedW.2,hNonSeed,
    hPN,hPE,hPC,hgN,hG1N,hG2N,hG1C,hG2C,hGreenEq,?_,?_⟩
  · intro x hx
    exact hWeight1 ⟨subset_closure hx.1,(hNN0 hx.2).1⟩
  · intro x hx
    exact hScalar1 ⟨subset_closure hx.1,(hNN0 hx.2).1⟩

end WeightedCalderon.PhysicalExterior
