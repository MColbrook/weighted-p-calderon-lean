module
public import ActualPairedSuperquadraticMetricL2Source
public import ActualSuperquadraticResidualGreenWindowData
public import GenericPairedBoundarySelectedGreenCovariance
import Mathlib.Tactic
/-! ORIGINAL actual quadratic DATA compare the WHOLE exterior H1 graphs of
two SAME selected enlarged H01 sources on different physical exterior rooms.
The actual G_i/M_i/L_i and actual source extensions remain EXPLICIT. The
metric-L2 T/N_i are constructed and fixed before ALL loads, and each selected
G_i's true exterior graph is used without substituting a local inverse.
This auxiliary adapter retains actual gluing G_i/he_i; the real measured
Green factories construct these witnesses in the final source assembly.
Codex AI; attributed actual DATA/metric-source
comparison and genuine enlarged H01 supported-source reading reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert WeightedCalderon.SuperquadraticSource
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)] [NeZero (m+1)]

theorem actual_superquadratic_paired_joined_kernels_agree
    (D Dhat₁ Dhat₂ : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hDATA : actualSuperquadraticDataForm D hp γ₁ a₁ hγ₁ ha₁=
      actualSuperquadraticDataForm D hp γ₂ a₂ hγ₂ ha₂)
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hΓhat₁ : frontier (Dhat₁.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓhat₂ : frontier (Dhat₂.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hO₁ : E.source⊆Dhat₁.carrier) (hO₂ : E.target⊆Dhat₂.carrier)
    (hΓS : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓT : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hFix : EqOn E id (frontier (D.carrier : Set (Space (m+1)))))
    (J : partialDirichletH1 ⟨E.target,E.open_target⟩ (frontier (Dhat₂.carrier : Set (Space (m+1)))) ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))))
    (hJ : ∀ u,(J u : H1SpaceOn (m+1) E.source)=
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget u.val)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (A₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.source)
    (A₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.target)
    (hRep₁ : ∀ i j,(A₁ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.source] (fun x => divergenceCoeff g₁ x i j))
    (hRep₂ : ∀ i j,(A₂ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.target] (fun x => divergenceCoeff g₂ x i j))
    (hB₁ : IsCoercive (exteriorMatrixForm ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁))

    (hB₂ : IsCoercive (exteriorMatrixForm ⟨E.target,E.open_target⟩
      (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂))
    (hBsym₁ : ∀ u v,exteriorMatrixForm ⟨E.source,E.open_source⟩
      (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁ u v =
      exteriorMatrixForm ⟨E.source,E.open_source⟩
        (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁ v u)
    (hBsym₂ : ∀ u v,exteriorMatrixForm ⟨E.target,E.open_target⟩
      (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂ u v =
      exteriorMatrixForm ⟨E.target,E.open_target⟩
        (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂ v u)
    (hn : 3 ≤ m+1)
    (hClosure₁ : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat₁.carrier)
    (hClosure₂ : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat₂.carrier)
    (hExterior₁ : E.source = (Dhat₁.carrier : Set (Space (m+1))) \ closure D.carrier)
    (hExterior₂ : E.target = (Dhat₂.carrier : Set (Space (m+1))) \ closure D.carrier)
    (hFront₁ : frontier E.source = frontier (D.carrier : Set (Space (m+1))) ∪
      frontier (Dhat₁.carrier : Set (Space (m+1))))
    (hFront₂ : frontier E.target = frontier (D.carrier : Set (Space (m+1))) ∪
      frontier (Dhat₂.carrier : Set (Space (m+1))))
    (hne₁ : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),a₁ x ≠ 0)
    (hne₂ : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),a₂ x ≠ 0)
    (T₁ T₂ : Set (Space (m+1))) (hT₁ : IsOpen T₁) (hT₂ : IsOpen T₂)
    (hTD₁ : T₁ ⊆ Dhat₁.carrier) (hTD₂ : T₂ ⊆ Dhat₂.carrier)
    (hTA₁ : T₁ ⊆ Accessibility.exteriorAccessible D.carrier a₁)
    (hTA₂ : T₂ ⊆ Accessibility.exteriorAccessible D.carrier a₂)
    (hΓT₁ : frontier (D.carrier : Set (Space (m+1))) ⊆ T₁)
    (hΓT₂ : frontier (D.carrier : Set (Space (m+1))) ⊆ T₂)
    (hOT₁ : E.source ⊆ T₁) (hOT₂ : E.target ⊆ T₂)
    (gJ₁ gJ₂ : MetricField (m+1))
    (hgJ₁ : SmoothMetric T₁ gJ₁) (hgJ₂ : SmoothMetric T₂ gJ₂)
    (hMatchD₁ : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ T₁,∀ i j,
      divergenceCoeff gJ₁ x i j=LinearizedLocal.coefficient p γ₁ a₁ i j x)
    (hMatchD₂ : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ T₂,∀ i j,
      divergenceCoeff gJ₂ x i j=LinearizedLocal.coefficient p γ₂ a₂ i j x)
    (hMatchO₁ : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) E.source,
      x ∈ T₁ → divergenceCoeff gJ₁ x i j=A₁ i j x)
    (hMatchO₂ : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) E.target,
      x ∈ T₂ → divergenceCoeff gJ₂ x i j=A₂ i j x)
    (H₁ H₂ : (Space (m+1))×(Space (m+1))→ℝ)
    (hFam₁ : ∀ K : Set (Space (m+1)),IsCompact K → K ⊆ T₁ →
      ∀ w : SuperquadraticCompactGreenWindow D Dhat₁ ⟨E.source,E.open_source⟩ hp
        γ₁ a₁ hγ₁ ha₁ A₁ hB₁ hΓhat₁ T₁ gJ₁ K,
        EqOn H₁ w.kernel (OffDiagonal (w.room : Set (Space (m+1)))))
    (hFam₂ : ∀ K : Set (Space (m+1)),IsCompact K → K ⊆ T₂ →
      ∀ w : SuperquadraticCompactGreenWindow D Dhat₂ ⟨E.target,E.open_target⟩ hp
        γ₂ a₂ hγ₂ ha₂ A₂ hB₂ hΓhat₂ T₂ gJ₂ K,
        EqOn H₂ w.kernel (OffDiagonal (w.room : Set (Space (m+1))))) :
    ∀ x y,x ∈ E.source → y ∈ E.source → x≠y →
      H₁ (x,y)=H₂ (E x,E y) := by
  classical
  intro x y hx hy hne
  let K₁ : Set (Space (m+1)) := {x,y}
  let K₂ : Set (Space (m+1)) := {E x,E y}
  have hK₁ : IsCompact K₁ := (isCompact_singleton : IsCompact ({y} : Set (Space (m+1)))).insert x
  have hK₂ : IsCompact K₂ :=
    (isCompact_singleton : IsCompact ({E y} : Set (Space (m+1)))).insert (E x)
  have hK₁T : K₁ ⊆ T₁ := by
    intro z hz
    change z=x ∨ z=y at hz
    rcases hz with rfl|rfl
    · exact hOT₁ hx
    · exact hOT₁ hy
  have hK₂T : K₂ ⊆ T₂ := by
    intro z hz
    change z=E x ∨ z=E y at hz
    rcases hz with rfl|rfl
    · exact hOT₂ (E.map_source hx)
    · exact hOT₂ (E.map_source hy)
  obtain ⟨w₁,hSym₁,hLocal₁⟩ :=
    exists_actual_superquadratic_residual_green_window_data
      D Dhat₁ ⟨E.source,E.open_source⟩ hn hClosure₁ hExterior₁ hFront₁
      hp γ₁ a₁ hγ₁ ha₁ hne₁ A₁ hB₁ hBsym₁
      T₁ hT₁ hTD₁ hTA₁ hΓT₁ gJ₁ hgJ₁ hMatchD₁ hMatchO₁ K₁ hK₁ hK₁T
  obtain ⟨w₂,hSym₂,hLocal₂⟩ :=
    exists_actual_superquadratic_residual_green_window_data
      D Dhat₂ ⟨E.target,E.open_target⟩ hn hClosure₂ hExterior₂ hFront₂
      hp γ₂ a₂ hγ₂ ha₂ hne₂ A₂ hB₂ hBsym₂
      T₂ hT₂ hTD₂ hTA₂ hΓT₂ gJ₂ hgJ₂ hMatchD₂ hMatchO₂ K₂ hK₂ hK₂T
  have hForms : HilbertBoundary.projectedBoundaryForm
      (actualSuperquadraticInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
      (actualSuperquadraticBoundaryLift D hp γ₁ a₁ hγ₁ ha₁) =
      HilbertBoundary.projectedBoundaryForm
      (actualSuperquadraticInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
      (actualSuperquadraticBoundaryLift D hp γ₂ a₂ hγ₂ ha₂) := by
    rw [← actualSuperquadraticDataForm_eq_projected,
      ← actualSuperquadraticDataForm_eq_projected]
    exact hDATA
  obtain ⟨T,N₁,N₂,hT,hTi,hN₁,hN₂,hCompare⟩ :=
    actual_bounded_boundary_forms_paired_selected_green_kernel_covariance
      D Dhat₁ Dhat₂
      (actualSuperquadraticInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
      (actualSuperquadraticBoundaryLift D hp γ₁ a₁ hγ₁ ha₁)
      (actualSuperquadraticInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
      (actualSuperquadraticBoundaryLift D hp γ₂ a₂ hγ₂ ha₂)
      hForms E hE hEi hTarget hΓhat₁ hΓhat₂ hO₁ hO₂ hΓS hΓT hFix J hJ
      g₁ g₂ hg₁ hg₂ hMetric A₁ A₂ hRep₁ hRep₂ hB₁
      w₁.gluing w₁.exterior w₂.gluing w₂.exterior hB₂
  have hx₁ : x ∈ w₁.room := w₁.covers (Or.inr (by simp [K₁]))
  have hy₁ : y ∈ w₁.room := w₁.covers (Or.inr (by simp [K₁]))
  have hx₂ : E x ∈ w₂.room := w₂.covers (Or.inr (by simp [K₂]))
  have hy₂ : E y ∈ w₂.room := w₂.covers (Or.inr (by simp [K₂]))
  have hneE : E x ≠ E y := fun he => hne (E.injOn hx hy he)
  calc
    H₁ (x,y)=w₁.kernel (x,y) := hFam₁ K₁ hK₁ hK₁T w₁ ⟨hx₁,hy₁,hne⟩
    _ = w₂.kernel (E x,E y) := hCompare
      (divergenceCoeff w₁.model) (divergenceCoeff w₂.model)
      (smoothMetric_divergenceCoeff_global w₁.model w₁.smoothModel)
      (smoothMetric_divergenceCoeff_global w₂.model w₂.smoothModel)
      w₁.nativeElliptic w₂.nativeElliptic
      (w₁.sourceRoom : Set (Space (m+1))) (w₂.sourceRoom : Set (Space (m+1)))
      w₁.nativeWindow w₂.nativeWindow hSym₁ hLocal₁ hSym₂ hLocal₂
      x y ⟨hx₁,hx⟩ ⟨hy₁,hy⟩ hx₂ hy₂ hne
    _ = H₂ (E x,E y) := (hFam₂ K₂ hK₂ hK₂T w₂ ⟨hx₂,hy₂,hneE⟩).symm

end WeightedCalderon.PhysicalExterior
