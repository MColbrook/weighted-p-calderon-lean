module
public import ActualPairedSelectedGreenPhysicalIsometry
public import ExteriorAgreementPhysicalBoundarySide
/-! The SAME COMPOSED physical map fixes the actual frontier and preserves
the original interior. Exterior identity is used ONLY for the constructed
transition F0; the actual signed Phi supplies its true frontier/side laws.
No identity differential is inferred for Phi or the composed physical map.
Codex AI; attributed true exterior boundary/vertical
side arguments and actual partial-homeomorphism composition reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN Metric
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem exists_actual_paired_selected_green_boundary_physical_isometry
    (hn : 3 ≤ m+1) (D0 D₁ D₂ : SmoothBoundedDomain (m+1))
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    {α₁ α₂ : ℝ}
    (hA₁ : AEUniformlyElliptic (w1MatrixBase
      (globalSmoothTensorGraph D₁ (divergenceCoeff g₁)
        (smoothMetric_divergenceCoeff_global g₁ hg₁) 1)) α₁)
    (hA₂ : AEUniformlyElliptic (w1MatrixBase
      (globalSmoothTensorGraph D₂ (divergenceCoeff g₂)
        (smoothMetric_divergenceCoeff_global g₂ hg₂) 1)) α₂)
    (Q₁ : DerivLp (m+1) 2 (D₁.carrier : Set Y) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₁.carrier : Set Y))
    (Q₂ : DerivLp (m+1) 2 (D₂.carrier : Set Y) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₂.carrier : Set Y))
    (V₁ V₂ : Set Y)
    (w1 : ActualMatchedKernelWindow D0 D₁ (divergenceCoeff g₁)
      (smoothMetric_divergenceCoeff_global g₁ hg₁) hA₁ Q₁ V₁)
    (w2 : ActualMatchedKernelWindow D0 D₂ (divergenceCoeff g₂)
      (smoothMetric_divergenceCoeff_global g₂ hg₂) hA₂ Q₂ V₂)
    (E Φ : OpenPartialHomeomorph Y Y)
    (hExterior : E.source=(D₁.carrier : Set Y)\closure (D0.carrier : Set Y))
    (hFront : frontier E.source=frontier (D0.carrier : Set Y)∪frontier (D₁.carrier : Set Y))
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦi : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hCommon : EqOn Φ E E.source)
    (hKernel :
      let H₁ := actualMatchedKernelFunction D₁ (divergenceCoeff g₁)
        (smoothMetric_divergenceCoeff_global g₁ hg₁) hA₁ w1.residual
      let H₂ := actualMatchedKernelFunction D₂ (divergenceCoeff g₂)
        (smoothMetric_divergenceCoeff_global g₂ hg₂) hA₂ w2.residual
      ∀ x y,x∈(w1.room : Set Y)∩E.source → y∈(w1.room : Set Y)∩E.source →
        E x∈(w2.room : Set Y) → E y∈(w2.room : Set Y) → x≠y →
        H₁ (x,y)=H₂ (E x,E y))
    (P : Y) (hP : P∈frontier (D0.carrier : Set Y))
    (hPΦ : P∈Φ.source)
    (hΦFix : EqOn Φ id (frontier (D0.carrier : Set Y)))
    (hΦSide : MapsTo Φ (Φ.source∩(D0.carrier : Set Y)) (D0.carrier : Set Y)) :
    ∃ F : OpenPartialHomeomorph Y Y,
      P∈F.source ∧ P∈F.target ∧ F P=P ∧
      F.source⊆(w1.room : Set Y) ∧ F.target⊆(w2.room : Set Y) ∧
      F.source⊆D₁.carrier ∧ F.target⊆D₂.carrier ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      EqOn g₁ (pullbackMetric g₂ F) F.source ∧
      ∃ V : Set Y,IsOpen V ∧ P∈V ∧ V⊆F.source ∧
        EqOn F id (V∩frontier (D0.carrier : Set Y)) ∧
        MapsTo F (V∩(D0.carrier : Set Y)) (D0.carrier : Set Y) := by
  obtain ⟨r,F0,F,hr,hB1,hBΦ,hMap,hP0s,hP0t,hFix0,hF0S,hF0T,hF0,hF0i,hIso0,
    hFS,hFT,hFun,hInv,hPFs,hPFt,hFix,hSourceD,hTargetD,hF,hFi,hIso,
    U,hU,hPU,hU0,hId,hEqE⟩ :=
    exists_actual_paired_selected_green_composed_physical_isometry
      hn D0 D₁ D₂ g₁ g₂ hg₁ hg₂ hA₁ hA₂ Q₁ Q₂ V₁ V₂ w1 w2 E Φ
      hExterior hFront hMetric hΦ hΦi hCommon hKernel P hP hPΦ (hΦFix hP)
  let O : Opens Y := ⟨E.source,E.open_source⟩
  have hF0U : ContDiffOn ℝ ∞ F0 U := hF0.mono hU0
  have hExteriorId : EqOn F0 id (((O : Set Y)∩ball P r)∩U) :=
    fun x hx => hId ⟨hx.1.1,hx.2⟩
  obtain ⟨V,hV,hPV,hVU,hBoundary0,hDF0,hInside0⟩ :=
    exists_boundary_fixed_interior_preserving_neighborhood_of_exterior_agreement
      D0 D₁ O hFront isOpen_ball hU F0 hF0U hExteriorId P
      (mem_ball_self hr) hPU hP
  have hSourceRoom : F.source⊆(w1.room : Set Y) := by
    rw [hFS]
    exact hF0S.trans hB1
  have hTargetRoom : F.target⊆(w2.room : Set Y) := by
    rw [hFT]
    rintro y ⟨x,hx,rfl⟩
    exact hMap (hF0T hx)
  have hVS : V⊆F.source := by
    intro x hx
    rw [hFS]
    exact hU0 (hVU hx).1
  have hBoundary : EqOn F id (V∩frontier (D0.carrier : Set Y)) := by
    intro x hx
    rw [hFun,Function.comp_apply,hBoundary0 hx]
    exact hΦFix hx.2
  have hInside : MapsTo F (V∩(D0.carrier : Set Y)) (D0.carrier : Set Y) := by
    intro x hx
    rw [hFun,Function.comp_apply]
    apply hΦSide
    exact ⟨hBΦ (hF0T (F0.map_source (hU0 (hVU hx.1).1))),hInside0 hx⟩
  exact ⟨F,hPFs,hPFt,hFix,hSourceRoom,hTargetRoom,hSourceD,hTargetD,hF,hFi,hIso,
    V,hV,hPV,hVS,hBoundary,hInside⟩

end WeightedCalderon.PhysicalExterior
