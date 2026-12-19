module
public import ActualSelectedGreenSignedChart
public import ActualNativeFirstAnnularSecondIsometry
public import ActualSignedIsometryComposition
/-! TWO actual selected Green windows and their proved physical exterior
comparison construct the true COMPOSED local isometry at every frontier point.
The second kernel is transported on a constructed signed ball; first-native
pole range, true harmonic/annular transport and actual metric continuation
construct the transition. The final map is Phi after that transition.
No physical map, harmonic frame, transformed Green distribution, raw boundary
metric equality or derivative-identity certificate is supplied.
Codex AI; attributed measured Green, physical geometry,
annular continuation and genuine smooth composition proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN Metric
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem exists_actual_paired_selected_green_composed_physical_isometry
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
    (hPΦ : P∈Φ.source) (hFixΦ : Φ P=P) :
    ∃ (r : ℝ) (F0 F : OpenPartialHomeomorph Y Y),
      0<r ∧ ball P r⊆(w1.room : Set Y) ∧ ball P r⊆Φ.source ∧
      MapsTo Φ (ball P r) (w2.room : Set Y) ∧
      P∈F0.source ∧ P∈F0.target ∧ F0 P=P ∧
      F0.source⊆ball P r ∧ F0.target⊆ball P r ∧
      ContDiffOn ℝ ∞ F0 F0.source ∧ ContDiffOn ℝ ∞ F0.symm F0.target ∧
      EqOn g₁ (pullbackMetric (pullbackMetric g₂ Φ) F0) F0.source ∧
      F.source=F0.source ∧ F.target=Φ '' F0.target ∧
      (F : Y→Y)=Φ ∘ F0 ∧ (F.symm : Y→Y)=F0.symm ∘ Φ.symm ∧
      P∈F.source ∧ P∈F.target ∧ F P=P ∧
      F.source⊆D₁.carrier ∧ F.target⊆D₂.carrier ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      EqOn g₁ (pullbackMetric g₂ F) F.source ∧
      ∃ U : Set Y,IsOpen U ∧ P∈U ∧ U⊆F0.source ∧
        EqOn F0 id (E.source∩U) ∧ EqOn F E (E.source∩U) := by
  let H₁ := actualMatchedKernelFunction D₁ (divergenceCoeff g₁)
    (smoothMetric_divergenceCoeff_global g₁ hg₁) hA₁ w1.residual
  let H₂ := actualMatchedKernelFunction D₂ (divergenceCoeff g₂)
    (smoothMetric_divergenceCoeff_global g₂ hg₂) hA₂ w2.residual
  obtain ⟨r,hr,hB1,hBΦ,hMap,hgPull,hHKPull,hAnnPull⟩ :=
    exists_actual_selected_green_in_signed_source_chart
      D0 D₂ g₂ hg₂ hA₂ Q₂ V₂ w2 Φ hΦ hΦi P hP hPΦ hFixΦ
      (w1.room : Set Y) w1.room.isOpen (w1.frontier_inside hP)
  let S : Opens Y := ⟨ball P r,isOpen_ball⟩
  let O : Opens Y := ⟨E.source,E.open_source⟩
  let hg1S : SmoothMetric (S : Set Y) g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono (subset_univ _),fun x _ => hg₁.2 x (mem_univ _)⟩
  obtain ⟨hT,hSym,hReg,hOff⟩ :=
    ActualMatchedKernelWindow.metric_native_on_subroom
      D0 D₁ g₁ hg₁ hA₁ Q₁ V₁ w1 S hB1
  have hMetricSigned : EqOn g₁ (pullbackMetric g₂ Φ) (E.source∩(S : Set Y)) := by
    intro x hx
    have hGerm : (E : Y→Y)=ᶠ[𝓝 x] Φ := by
      filter_upwards [E.open_source.mem_nhds hx.1] with z hz
      exact (hCommon hz).symm
    exact (hMetric hx.1).trans (pullbackMetric_congr_germ g₂ hGerm)
  have hGreenSigned : EqOn H₁ (fun z => H₂ (Φ z.1,Φ z.2))
      (OffDiagonal (E.source∩(S : Set Y))) := by
    rintro ⟨x,y⟩ ⟨hx,hy,hne⟩
    change H₁ (x,y)=H₂ (Φ x,Φ y)
    rw [hCommon hx.1,hCommon hy.1]
    apply hKernel x y ⟨hB1 hx.2,hx.1⟩ ⟨hB1 hy.2,hy.1⟩
    · rw [←hCommon hx.1]
      exact hMap hx.2
    · rw [←hCommon hy.1]
      exact hMap hy.2
    · exact hne
  obtain ⟨F0,hP0s,hP0t,hFix0,hF0S,hF0T,hF0,hF0i,hIso0,U,hU,hPU,hU0,hId0⟩ :=
    exists_actual_isometry_from_native_first_annular_second hn D0 D₁ O S
      hExterior hFront (hB1.trans w1.inside) (Metric.isConnected_ball hr)
      g₁ (pullbackMetric g₂ Φ) hg1S hgPull _ hT hSym
      H₁ (fun z => H₂ (Φ z.1,Φ z.2)) hReg hOff hHKPull hAnnPull
      hMetricSigned hGreenSigned P hP (mem_ball_self hr)
  obtain ⟨F,hFS,hFT,hFun,hInv,hPFs,hPFt,hFix,hF,hFi,hIso⟩ :=
    exists_actual_composed_signed_physical_isometry Φ F0 hΦ hΦi hF0 hF0i
      (hF0S.trans hBΦ) (hF0T.trans hBΦ) g₁ g₂ hIso0 P hP0s hP0t hFix0 hFixΦ
  have hSourceD : F.source⊆D₁.carrier := by
    rw [hFS]
    exact hF0S.trans (hB1.trans w1.inside)
  have hTargetD : F.target⊆D₂.carrier := by
    rw [hFT]
    rintro y ⟨x,hx,rfl⟩
    exact w2.inside (hMap (hF0T hx))
  have hId : EqOn F0 id (E.source∩U) := by
    intro x hx
    exact hId0 ⟨⟨hx.1,hF0S (hU0 hx.2)⟩,hx.2⟩
  have hEqE : EqOn F E (E.source∩U) := by
    intro x hx
    rw [hFun,Function.comp_apply,hId hx]
    exact hCommon hx.1
  exact ⟨r,F0,F,hr,hB1,hBΦ,hMap,hP0s,hP0t,hFix0,hF0S,hF0T,hF0,hF0i,hIso0,
    hFS,hFT,hFun,hInv,hPFs,hPFt,hFix,hSourceD,hTargetD,hF,hFi,hIso,
    U,hU,hPU,hU0,hId,hEqE⟩

end WeightedCalderon.PhysicalExterior
