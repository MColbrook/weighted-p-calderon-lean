module
public import ActualSourceExteriorTraceLifting
public import ActualSingularExteriorSource
public import ExteriorPhysicalL2Source
public import ExteriorContinuousMatrixForm
public import ExteriorInnerLifting
public import SourceExtension
public import PartialDirichletPoincare
public import ExteriorSupportedPoincare
import Mathlib.Tactic

/-! Original actual singular DATA gives equal physical exterior volume-source readouts.
The geometry, coefficient classes and common coercive form are fixed before ALL backgrounds and ALL loads.
Source-only genuine exterior physical matrix form.
All actual SAME-flow enlarged/exterior geometry, both C1 atlases, full
outer-zero-trace H1 space, bounded physical fractional inner trace/right
inverse, one actual compact cutoff and Poincare constant are constructed.
A SEPARATE given smooth SPD exterior coefficient aE is realized as actual
L-infinity coordinate classes. Compact extrema derive ellipticity and
true form coercivity. The literal energy remains integral aE grad u grad v.
The geometric collar metric g and physical coefficient aE stay explicit
and distinct. No caller exterior-space/form/coercivity certificate occurs.
Original nonlinear regularity, interface PDE gluing and Green kernel
realization remain separate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open MeasureTheory WeightedCalderon.DistributionRegularity
open Set Metric Topology CalderonN SobolevSpace TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open WeightedCalderon.PhysicalExterior
open SobolevSpace.GraphSpace
open scoped ContDiff ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem actual_singular_data_exterior_matrix_source_eq
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (hData : actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ =
      actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1)))
    (aNative : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O S aNative))
    (σ : DerivLp (m+1) 2 (O : Set (Space (m+1)))) :
    (exteriorMatrixSource O S aNative hB
      (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁).toSubmodule
      (actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ O S) σ).1 =
    (exteriorMatrixSource O S aNative hB
      (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂).toSubmodule
      (actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ O S) σ).1 := by
  exact actual_singular_data_exterior_source_eq D hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂
    ha₁ ha₂ hne₁ hne₂ hData O S (exteriorMatrixForm O S aNative) hB (exteriorL2Load O S σ)

end WeightedCalderon.PhysicalExterior

namespace WeightedCalderon.GreenSource
open MeasureTheory WeightedCalderon.DistributionRegularity
open Set Metric Topology CalderonN SobolevSpace TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open WeightedCalderon.PhysicalExterior
open SobolevSpace.GraphSpace
open scoped ContDiff ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
theorem exists_actual_source_singular_data_exterior_readout
    (D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (aE : MetricField (m+1)) (haE : SmoothMetric univ aE)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1)))⊆U) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
      (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
      (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
      (r : ℝ) (F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (δ : ℝ)
      (Dhat : SmoothBoundedDomain (m+1))
      (A O : TopologicalSpace.Opens (X (m+1))),
      0<r ∧ 0<δ ∧
      GeodesicFlowOn (fun _ => g)
        (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r F ∧
      let E := sourceBoundarySharedNormalEndpoint (A := B) F g
      let V := (univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ) δ
      IsOpen (E '' V) ∧ E '' V⊆U ∧
      (∀ q∈V,(E q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) ∧
        ‖q.2 • sourceBoundaryMetricNormal (A := B) g q.1‖<r) ∧
      (Dhat.carrier : Set (X (m+1))) =
        (D.carrier : Set (X (m+1))) ∪
          E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ
            Ioo (-δ/2) (δ/2)) ∧
      (A : Set (X (m+1))) =
        E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-7*δ/8) 0) ∧
      (O : Set (X (m+1))) =
        E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ/2) 0) ∧
      closure (D.carrier : Set (X (m+1)))⊆Dhat.carrier ∧
      (O : Set (X (m+1))) =
        (Dhat.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1))) ∧
      (O : Set (X (m+1)))⊆A ∧ (A : Set (X (m+1)))⊆U ∧
      Bornology.IsBounded (A : Set (X (m+1))) ∧
      Bornology.IsBounded (O : Set (X (m+1))) ∧
      HasSmoothBoundary A ∧ HasSmoothBoundary O ∧
      Disjoint (A : Set (X (m+1))) (closure (D.carrier : Set (X (m+1)))) ∧
      ∃ BA : Boundary.C1ExtensionAtlas (m+1) (A : Set (X (m+1))),
        (∀ i : Fin BA.N,ContDiff ℝ ∞ (fun z => BA.chart i z)) ∧
        (∀ i : Fin BA.N,ContDiff ℝ ∞ (fun z => (BA.chart i).symm z)) ∧
      ∃ BO : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))),
        (∀ i : Fin BO.N,ContDiff ℝ ∞ (fun z => BO.chart i z)) ∧
        (∀ i : Fin BO.N,ContDiff ℝ ∞ (fun z => (BO.chart i).symm z)) ∧
      ∃ H : V ≃ₜ (E '' V),
        (∀ q,(H q : X (m+1))=E (q : frontier (D.carrier : Set (X (m+1))) × ℝ)) ∧
        frontier (Dhat.carrier : Set (X (m+1))) =
          range (fun q : frontier (D.carrier : Set (X (m+1))) => E (q,-δ/2)) ∧
        frontier (O : Set (X (m+1))) =
          frontier (D.carrier : Set (X (m+1))) ∪ frontier (Dhat.carrier : Set (X (m+1))) ∧
        letI : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))) := BO
        ∃ (χ : X (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ),
          tsupport χ ⊆ U ∩ (Dhat.carrier : Set (X (m+1))) ∧
          EqOn χ (fun _ => 1) (frontier (D.carrier : Set (X (m+1)))) ∧
        ∃ hχzero : EqOn χ (fun _ => 0) (frontier (Dhat.carrier : Set (X (m+1)))),
        ∃ hΓO : frontier (D.carrier : Set (X (m+1))) ⊆ frontier (O : Set (X (m+1))),
          (∀ u : partialDirichletH1 O (frontier (Dhat.carrier : Set (X (m+1)))),
            physicalBoundaryValueTwo D
              (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (X (m+1)))) u) =
            innerSurfaceTrace D O hΓO (u : HkSpaceOn (m+1) 1 (O : Set (X (m+1))))) ∧
          (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (X (m+1))))).comp
            (exteriorInnerLift D O (frontier (Dhat.carrier : Set (X (m+1))))
              isClosed_frontier.measurableSet χ hχ hχc hχzero) =
            ContinuousLinearMap.id ℝ (BoundaryData D 2) ∧
        ∃ C : ℝ,0<C ∧
          (∀ u : partialDirichletH1 O (frontier (Dhat.carrier : Set (X (m+1)))),
            ‖u‖≤C*‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (X (m+1))))‖) ∧
        ∃ (aNative : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (X (m+1)))) (α : ℝ),
          (∀ i j,(aNative i j : X (m+1) → ℝ)
            =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (X (m+1)))] fun x => aE x i j) ∧
          AEUniformlyElliptic aNative α ∧ AESymmetricCoefficient aNative ∧
          ∃ hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (X (m+1)))) aNative),
          (∀ u v : partialDirichletH1 O (frontier (Dhat.carrier : Set (X (m+1)))),
            Integrable (fun x => ∑ i,∑ j,aE x i j *
              (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (X (m+1)))) x) j *
              (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (X (m+1)))) x) i)
                (SobolevSpace.domainMeasure (m+1) (O : Set (X (m+1)))) ∧
            exteriorMatrixForm O (frontier (Dhat.carrier : Set (X (m+1)))) aNative u v =
              ∫ x,∑ i,∑ j,aE x i j *
                (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (X (m+1)))) x) j *
                (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (X (m+1)))) x) i
                  ∂SobolevSpace.domainMeasure (m+1) (O : Set (X (m+1)))) ∧
          ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1<p) (hp2 : p<2)
            (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
            (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
            (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
            (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
            (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
            (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
            (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0),
            actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ =
              actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ →
            ∀ σ : DerivLp (m+1) 2 (O : Set (Space (m+1))),
            (exteriorMatrixSource O (frontier (Dhat.carrier : Set (Space (m+1))))
              aNative hB
              (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁).toSubmodule
              (actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ O
                (frontier (Dhat.carrier : Set (Space (m+1))))) σ).1 =
            (exteriorMatrixSource O (frontier (Dhat.carrier : Set (Space (m+1))))
              aNative hB
              (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂).toSubmodule
              (actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ O
                (frontier (Dhat.carrier : Set (Space (m+1))))) σ).1 := by
  obtain ⟨B,he,hs,r,F,δ,Dhat,A,O,hr,hδ,hF,hOpen,hEU,hSide,hHat,hA,hO,hClosure,
    hExterior,hOA,hAU,hBoundA,hBoundO,hSmoothA,hSmoothO,hDisjointA,
    BA,hea,hsa,BO,heo,hso,H,hH,hFrontHat,hFrontO,
    χ,hχ,hχc,hχRoom,hχone,hχzero,hΓO,hValue,hLift,C,hC,hPoincare⟩ :=
    exists_actual_source_exterior_trace_lifting D g hg U hU hΓU
  letI : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))) := BO
  have hcont : Continuous aE := continuous_pi (fun i => continuous_pi
    (fun j => (contDiffOn_univ.mp (haE.1 i j)).continuous))
  obtain ⟨lo,hi,hEll,hSym,hCoercive,hIntegral⟩ :=
    exists_coercive_exterior_form_of_compactSPD O hBoundO
      (frontier (Dhat.carrier : Set (X (m+1)))) aE hcont
      (fun x _hx => haE.2 x (mem_univ _)) ⟨C,hC,hPoincare⟩
  refine ⟨B,he,hs,r,F,δ,Dhat,A,O,hr,hδ,hF,hOpen,hEU,hSide,hHat,hA,hO,hClosure,
    hExterior,hOA,hAU,hBoundA,hBoundO,hSmoothA,hSmoothO,hDisjointA,
    BA,hea,hsa,BO,heo,hso,H,hH,hFrontHat,hFrontO,χ,hχ,hχc,hχRoom,hχone,hχzero,hΓO,
    hValue,hLift,C,hC,hPoincare,genericMatrixEntryLp O hcont hEll,lo,?_,
    genericMatrixEntryLp_elliptic O hcont hEll,hSym,hCoercive,hIntegral,?_⟩
  · intro i j
    exact genericMatrixEntryLp_ae O hcont hEll i j
  · intro p _ hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hData σ
    exact actual_singular_data_exterior_matrix_source_eq D hp hp2 γ₁ γ₂ a₁ a₂
      hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hData O (frontier (Dhat.carrier : Set (X (m+1))))
      (genericMatrixEntryLp O hcont hEll) hCoercive σ

end WeightedCalderon.GreenSource
