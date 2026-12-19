module
public import ActualSingularDataForm
public import ActualPhysicalDNFixedAtlasRapid
public import PhysicalFullBoundaryCutoff

/-! Equal ACTUAL intrinsic singular physical DATA imply rapid difference
of the genuine unlocalized SPD DN wave energies on EVERY chosen smooth
finite source atlas. The whole-frontier cutoff is constructed; the actual
AE physical extension theorem identifies BOTH independently selected wider
regular-cutoff realizations with their intrinsic forms. Both smoothing
kernels and rapid estimates come from genuine canonical source equations.
No cross-cutoff, rapid, kernel, matched-jet or singular-admissibility
certificate is an input. Whole-frontier nonvanishing, closure continuity
and true common smooth SPD collars remain explicit. Codex AI
Codex AI; attributed source/trace/Fourier proofs retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open SobolevSpace.Trace.C1
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_actual_equal_singular_data_full_matrix_wave_rapid
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (hData : actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁=
      actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (U₁ U₂ : Set (Space (m+1))) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (G₁ G₂ : CalderonN.MetricField (m+1))
    (hG₁ : CalderonN.SmoothMetric univ G₁) (hG₂ : CalderonN.SmoothMetric univ G₂)
    (hMatch₁ : EqOn G₁ (fun x i j => LinearizedLocal.coefficient p γ₁ a₁ i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U₁))
    (hMatch₂ : EqOn G₂ (fun x i j => LinearizedLocal.coefficient p γ₂ a₂ i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U₂))
    (hBoundary₁ : frontier (D.carrier : Set (Space (m+1)))⊆U₁)
    (hBoundary₂ : frontier (D.carrier : Set (Space (m+1)))⊆U₂) :
    ∃ (α₁ : ℝ) (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G₁ hG₁ 1)) α₁)
      (α₂ : ℝ) (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G₂ hG₂ 1)) α₂),
      ∀ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
        (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
        (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
        let P₁ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G₁ hG₁ 1)) hEll₁
        let P₂ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G₂ hG₂ 1)) hEll₂
        ∀ (i : Fin B.N) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
          tsupport ρ.toFun⊆(B.chart i).source →
          ∀ (d : Space m → ℂ) (hd : ContDiff ℝ ∞ d),HasCompactSupport d →
          tsupport d⊆@chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i →
          ∀ (ξ : Space m),ξ≠0 → ∀ N : ℕ,∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h →
            let r := physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.reCLM
            let s := physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.imCLM
            |(P₁ r r+P₁ s s)-(P₂ r r+P₂ s s)|≤C*h^N := by
  obtain ⟨η,hηU,hηone,hηId⟩ := exists_physical_full_boundary_cutoff D (U₁∩U₂) (hU₁.inter hU₂)
    (fun x hx => ⟨hBoundary₁ hx,hBoundary₂ hx⟩)
  have hFrontη : frontier (D.carrier : Set (Space (m+1)))⊆tsupport η.toFun := by
    intro x hx
    apply subset_tsupport
    change η.toFun x≠0
    rw [hηone x hx]
    norm_num
  obtain ⟨δ₁,V₁,hδ₁,hV₁,hVU₁,hband₁,α₁,hEll₁,χ₁,hχV₁,hχone₁,hRapid₁⟩ :=
    exists_actual_singular_DN_fixed_atlas_wave_rapid D hp hp2 γ₁ a₁ hγ₁ ha₁ U₁ hU₁ G₁ hG₁ hMatch₁
      η (fun x hx => hne₁ x hx.1) (fun x hx => hBoundary₁ hx.1)
  obtain ⟨δ₂,V₂,hδ₂,hV₂,hVU₂,hband₂,α₂,hEll₂,χ₂,hχV₂,hχone₂,hRapid₂⟩ :=
    exists_actual_singular_DN_fixed_atlas_wave_rapid D hp hp2 γ₂ a₂ hγ₂ ha₂ U₂ hU₂ G₂ hG₂ hMatch₂
      η (fun x hx => hne₂ x hx.1) (fun x hx => hBoundary₂ hx.1)
  have hone₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χ₁.toFun x=1 :=
    fun x hx => hχone₁ x ⟨hx,hFrontη hx⟩
  have hone₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χ₂.toFun x=1 :=
    fun x hx => hχone₂ x ⟨hx,hFrontη hx⟩
  have hwindow₁ : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ₁.toFun → δ₁≤‖a₁ x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    intro hxs
    exact hband₁ x ⟨hx,hχV₁ hxs⟩
  have hwindow₂ : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ₂.toFun → δ₂≤‖a₂ x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    intro hxs
    exact hband₂ x ⟨hx,hχV₂ hxs⟩
  let b₁ := actualContinuousSourceBounds D p γ₁ a₁ hγ₁ ha₁
  let b₂ := actualContinuousSourceBounds D p γ₂ a₂ hγ₂ ha₂
  let Q₁ := actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁
  let Q₂ := actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂
  have hQ₁ : Q₁=regularPhysicalBoundaryForm D hp hp2 b₁.upper δ₁ b₁.upper_nonneg hδ₁ γ₁ a₁
      b₁.weight_measurable b₁.field_measurable b₁.weight_nonneg b₁.weight_upper
      χ₁.toFun χ₁.contDiff χ₁.hasCompactSupport :=
    actualSingularDataForm_eq_regular D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ δ₁ hδ₁ χ₁ hwindow₁ hone₁
  have hQ₂ : Q₂=regularPhysicalBoundaryForm D hp hp2 b₂.upper δ₂ b₂.upper_nonneg hδ₂ γ₂ a₂
      b₂.weight_measurable b₂.field_measurable b₂.weight_nonneg b₂.weight_upper
      χ₂.toFun χ₂.contDiff χ₂.hasCompactSupport :=
    actualSingularDataForm_eq_regular D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ δ₂ hδ₂ χ₂ hwindow₂ hone₂
  refine ⟨α₁,hEll₁,α₂,hEll₂,?_⟩
  intro B he hs
  dsimp only
  intro i ρ hρ d hd hdc hds ξ hξ N
  obtain ⟨C₁,hC₁,hB₁⟩ := hRapid₁ B he hs i ρ hρ d hd hdc hds ξ hξ N
  obtain ⟨C₂,hC₂,hB₂⟩ := hRapid₂ B he hs i ρ hρ d hd hdc hds ξ hξ N
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro h hh
  let r := physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.reCLM
  let s := physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.imCLM
  let M₁ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G₁ hG₁ 1)) hEll₁
  let M₂ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G₂ hG₂ 1)) hEll₂
  let cut := physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
  let T := Q₁ (cut r) (cut r)+Q₁ (cut s) (cut s)
  let E₁ := M₁ (cut r) (cut r)+M₁ (cut s) (cut s)
  let E₂ := M₂ (cut r) (cut r)+M₂ (cut s) (cut s)
  have hQ : Q₁=Q₂ := hData
  have hb₁ : |T-E₁|≤C₁*h^N := by
    have hb := hB₁ h hh
    rw [←hQ₁] at hb
    change |(Q₁ (cut r) (cut r)-M₁ (cut r) (cut r))+
      (Q₁ (cut s) (cut s)-M₁ (cut s) (cut s))|≤C₁*h^N at hb
    have heq : T-E₁=(Q₁ (cut r) (cut r)-M₁ (cut r) (cut r))+
        (Q₁ (cut s) (cut s)-M₁ (cut s) (cut s)) := by dsimp only [T,E₁];ring
    rw [heq]
    exact hb
  have hb₂ : |T-E₂|≤C₂*h^N := by
    have hb := hB₂ h hh
    rw [←hQ₂] at hb
    change |(Q₂ (cut r) (cut r)-M₂ (cut r) (cut r))+
      (Q₂ (cut s) (cut s)-M₂ (cut s) (cut s))|≤C₂*h^N at hb
    rw [←hQ] at hb
    have heq : T-E₂=(Q₁ (cut r) (cut r)-M₂ (cut r) (cut r))+
        (Q₁ (cut s) (cut s)-M₂ (cut s) (cut s)) := by dsimp only [T,E₂];ring
    rw [heq]
    exact hb
  have hEnd : |E₁-E₂|≤(C₁+C₂)*h^N := by
    calc
      _ = |-(T-E₁)+(T-E₂)| := congrArg abs (by ring)
      _ ≤ |-(T-E₁)|+|T-E₂| := abs_add_le _ _
      _ ≤ C₁*h^N+C₂*h^N := by rw [abs_neg];exact add_le_add hb₁ hb₂
      _ = _ := by ring
  simpa only [E₁,E₂,cut,hηId,ContinuousLinearMap.id_apply] using hEnd

end WeightedCalderon.GreenSource
