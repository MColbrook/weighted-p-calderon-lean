module
public import ActualPairedSelectedGreenBoundaryIsometry
public import ActualBoundaryIsometryGauge
/-! The actual COMPOSED Green-derived physical map discharges the full
boundary-fixing/side/isometry hypotheses of the proved source Lemma 6.2.
The conclusion is local equality of the ORIGINAL nonlinear scalars and
weights. Actual original signed-band smoothness, weak PDE, tensor matching,
Dirichlet trace and ORIGINAL nonlinear flux remain explicit inputs.
No physical F, DF identity or raw boundary metric equality is assumed.
Codex AI; Root's separately reviewed full source
Cauchy/conformal rigidity and the actual composed Green map are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN Metric
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions Topology Gradient InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem exists_actual_paired_selected_green_original_boundary_gauge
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
    (hΦSide : MapsTo Φ (Φ.source∩(D0.carrier : Set Y)) (D0.carrier : Set Y))
    (p : ℝ) (hp : 1<p) (U : Set Y) (hU : IsOpen U) (hPU : P∈U)
    (γ1 γ2 u1 u2 : Y→ℝ)
    (hγ1 : ContDiffOn ℝ ∞ γ1 U) (hγ2 : ContDiffOn ℝ ∞ γ2 U)
    (hu1 : ContDiffOn ℝ ∞ u1 U) (hu2 : ContDiffOn ℝ ∞ u2 U)
    (hγ1pos : ∀ x∈U,0<γ1 x) (hγ2pos : ∀ x∈U,0<γ2 x)
    (hne1 : ∀ x∈U,gradient u1 x≠0) (hne2 : ∀ x∈U,gradient u2 x≠0)
    (heq1 : ∀ φ : SmoothTest ⟨U∩(D0.carrier : Set Y),hU.inter D0.carrier.isOpen⟩,
      (∫ x : Y,⟪flux p (γ1 x) (gradient u1 x),gradient (φ : Y→ℝ) x⟫_ℝ)=0)
    (heq2 : ∀ φ : SmoothTest ⟨U∩(D0.carrier : Set Y),hU.inter D0.carrier.isOpen⟩,
      (∫ x : Y,⟪flux p (γ2 x) (gradient u2 x),gradient (φ : Y→ℝ) x⟫_ℝ)=0)
    (hC1 : ∀ x∈U∩(D0.carrier : Set Y),∀ i j,
      divergenceCoeff g₁ x i j=LinearizedLocal.coefficient p γ1 (gradient u1) i j x)
    (hC2 : ∀ x∈U∩(D0.carrier : Set Y),∀ i j,
      divergenceCoeff g₂ x i j=LinearizedLocal.coefficient p γ2 (gradient u2) i j x)
    (hDir : EqOn u1 u2 (U∩frontier (D0.carrier : Set Y)))
    (hFlux : EqOn (originalNonlinearNormalFlux D0 p γ1 u1)
      (originalNonlinearNormalFlux D0 p γ2 u2) (U∩frontier (D0.carrier : Set Y))) :
    ∃ (F : OpenPartialHomeomorph Y Y) (W : Set Y),
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      EqOn g₁ (pullbackMetric g₂ F) F.source ∧
      IsOpen W ∧ P∈W ∧ W⊆F.source∩U ∧ IsConnected (W∩(D0.carrier : Set Y)) ∧
      EqOn F id (W∩(D0.carrier : Set Y)) ∧
      EqOn u1 u2 (W∩(D0.carrier : Set Y)) ∧
      EqOn γ1 γ2 (W∩(D0.carrier : Set Y)) := by
  obtain ⟨F,hPFs,hPFt,hFixP,hSourceRoom,hTargetRoom,hSourceD,hTargetD,hF,hFi,hMetricF,
    V,hV,hPV,hVF,hFix,hSide⟩ :=
    exists_actual_paired_selected_green_boundary_physical_isometry
      hn D0 D₁ D₂ g₁ g₂ hg₁ hg₂ hA₁ hA₂ Q₁ Q₂ V₁ V₂ w1 w2 E Φ
      hExterior hFront hMetric hΦ hΦi hCommon hKernel P hP hPΦ hΦFix hΦSide
  let N := V∩U
  have hN : IsOpen N := hV.inter hU
  have hPN : P∈N := ⟨hPV,hPU⟩
  have hNU : N⊆F.source∩U := fun x hx => ⟨hVF hx.1,hx.2⟩
  have hFixN : EqOn F id (N∩frontier (D0.carrier : Set Y)) :=
    fun x hx => hFix ⟨hx.1.1,hx.2⟩
  have hSideN : MapsTo F (N∩(D0.carrier : Set Y)) (D0.carrier : Set Y) :=
    fun x hx => hSide ⟨hx.1.1,hx.2⟩
  obtain ⟨W,hW,hPW,hWN,hConn,hId,hUs,hGs⟩ :=
    actual_boundary_gauge_from_matched_extension_isometry (by omega) p hp
      D0 U hU γ1 γ2 u1 u2 hγ1 hγ2 hu1 hu2 hγ1pos hγ2pos hne1 hne2
      heq1 heq2 g₁ g₂ hg₁ hg₂ hC1 hC2 hDir hFlux F hF hMetricF
      N hN hNU hFixN hSideN P hPN hP
  exact ⟨F,W,hF,hFi,hMetricF,hW,hPW,hWN.trans hNU,hConn,hId,hUs,hGs⟩

end WeightedCalderon.PhysicalExterior
