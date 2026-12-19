module
public import FullPaperBoundaryH12FormIdentification
public import FullPaperSuperquadraticDataFormCompactCost
public import FullPaperSingularDataFormCompactCost
public import ActualSuperquadraticExteriorSource
public import ActualSingularExteriorSource
/-! ANY given full rough preceding weighted boundary form identifies the
actual native DATA form. Its own one regular cutoff constructs a true positive
band; actual compact-lift cost and genuine trace density derive full equality.
No native-form, diagonal-identity, norm bound, smooth-density or compatible-lift
certificate is an extra input. Codex AI; attributed
full rough trace, actual compact weighted costs and native projected forms. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open WeightedCalderon.PhysicalExterior
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local instance : Fact (0 < m+1) := ⟨by omega⟩

private theorem regular_cutoff_positive_band
    (D : SmoothBoundedDomain (m+1)) (a : Space (m+1)→Space (m+1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (χ : Space (m+1)→ℝ)
    (hne : ∀ x∈closure (D.carrier : Set (Space (m+1)))∩tsupport χ,a x≠0) :
    ∃ δ : ℝ,0<δ ∧
      ∀ x∈(D.carrier : Set (Space (m+1)))∩tsupport χ,δ≤‖a x‖ := by
  let K := closure (D.carrier : Set (Space (m+1)))∩tsupport χ
  have hK : IsCompact K := D.bounded.isCompact_closure.inter_right (isClosed_tsupport χ)
  by_cases hNe : K.Nonempty
  · obtain ⟨x,hx,hMin⟩ := hK.exists_isMinOn hNe (ha.norm.mono inter_subset_left)
    exact ⟨‖a x‖,norm_pos_iff.mpr (hne x hx),
      fun y hy => hMin ⟨subset_closure hy.1,hy.2⟩⟩
  · refine ⟨1,by norm_num,?_⟩
    intro x hx
    exact (hNe ⟨x,subset_closure hx.1,hx.2⟩).elim

theorem native_superquadratic_form_of_pure_weighted_boundary_form
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsWeightedBoundaryForm D p γ a (fun _ => 1) B) :
    ∃ (A : SmoothBoundaryAtlas D) (hBound : IsBoundedSymmetricBoundaryH12Form D A B),
      nativeBoundaryH12FormPullback D A B hBound=
        actualSuperquadraticDataForm (toSourceDomain D) hp γ a hγ ha := by
  rcases hB with ⟨_hEta,⟨A,hBound⟩,_hPositive,
    χ,V,hχ,hχc,_hV,hΓV,hone,_hNon,hCost⟩
  let χT : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ) :=
    ⟨χ,hχ,hχc,subset_univ _⟩
  have hOne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χT.toFun x=1 := by
    intro x hx
    apply hone x
    apply hΓV
    refine ⟨hx,?_⟩
    change x∈closure (Function.support (fun _ : Space (m+1) => (1 : ℝ)))
    exact subset_closure (by simp)
  refine ⟨A,hBound,?_⟩
  apply nativeBoundaryH12FormPullback_eq_of_compact_diagonal D A B hBound
    (actualSuperquadraticDataForm (toSourceDomain D) hp γ a hγ ha)
  · intro F G
    rw [actualSuperquadraticDataForm_eq_projected]
    exact HilbertBoundary.boundaryForm_symmetric _ _ _
  · intro φ
    have hActual := actual_superquadratic_data_compact_cost_of_frontier_cutoff
      D hp γ a hγ ha χT hOne φ
    have hPure := hCost φ
    have hPure' : B (fun x => φ (x : Space (m+1))) (fun x => φ (x : Space (m+1)))=
        weightedBoundaryCost D.carrier p γ a
          (gradient (fun x => χT.toFun x*φ.toFun x)) := by
      simpa only [mul_one] using! hPure
    exact hPure'.trans hActual.symm

theorem native_singular_form_of_pure_weighted_boundary_form
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsWeightedBoundaryForm D p γ a (fun _ => 1) B) :
    ∃ (A : SmoothBoundaryAtlas D) (hBound : IsBoundedSymmetricBoundaryH12Form D A B),
      nativeBoundaryH12FormPullback D A B hBound=
        actualSingularDataForm (toSourceDomain D) hp hp2 γ a hγ ha hne := by
  rcases hB with ⟨_hEta,⟨A,hBound⟩,_hPositive,
    χ,V,hχ,hχc,_hV,hΓV,hone,hNon,hCost⟩
  let χT : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ) :=
    ⟨χ,hχ,hχc,subset_univ _⟩
  have hOne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χT.toFun x=1 := by
    intro x hx
    apply hone x
    apply hΓV
    refine ⟨hx,?_⟩
    change x∈closure (Function.support (fun _ : Space (m+1) => (1 : ℝ)))
    exact subset_closure (by simp)
  obtain ⟨δ,hδ,hReg⟩ := regular_cutoff_positive_band D a ha χ hNon
  refine ⟨A,hBound,?_⟩
  apply nativeBoundaryH12FormPullback_eq_of_compact_diagonal D A B hBound
    (actualSingularDataForm (toSourceDomain D) hp hp2 γ a hγ ha hne)
  · intro F G
    rw [actualSingularDataForm_eq_projected]
    exact HilbertBoundary.boundaryForm_symmetric _ _ _
  · intro φ
    have hActual := actual_singular_data_compact_cost_of_regular_cutoff
      D hp hp2 γ a hγ ha hne χT hOne δ hδ hReg φ
    have hPure := hCost φ
    have hPure' : B (fun x => φ (x : Space (m+1))) (fun x => φ (x : Space (m+1)))=
        weightedBoundaryCost D.carrier p γ a
          (gradient (fun x => χT.toFun x*φ.toFun x)) := by
      simpa only [mul_one] using! hPure
    exact hPure'.trans hActual.symm

theorem actual_superquadratic_DATA_eq_of_same_pure_weighted_boundary_form
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : WeakProblem.SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : WeakProblem.SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB₁ : IsWeightedBoundaryForm D p γ₁ a₁ (fun _ => 1) B)
    (hB₂ : IsWeightedBoundaryForm D p γ₂ a₂ (fun _ => 1) B) :
    actualSuperquadraticDataForm (toSourceDomain D) hp γ₁ a₁ hγ₁ ha₁=
      actualSuperquadraticDataForm (toSourceDomain D) hp γ₂ a₂ hγ₂ ha₂ := by
  obtain ⟨A₁,hA₁,h₁⟩ := native_superquadratic_form_of_pure_weighted_boundary_form
    D hp γ₁ a₁ hγ₁ ha₁ B hB₁
  obtain ⟨A₂,hA₂,h₂⟩ := native_superquadratic_form_of_pure_weighted_boundary_form
    D hp γ₂ a₂ hγ₂ ha₂ B hB₂
  exact h₁.symm.trans
    ((nativeBoundaryH12FormPullback_atlas_independent D A₁ A₂ B hA₁ hA₂).trans h₂)

theorem actual_singular_DATA_eq_of_same_pure_weighted_boundary_form
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : WeakProblem.SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : WeakProblem.SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB₁ : IsWeightedBoundaryForm D p γ₁ a₁ (fun _ => 1) B)
    (hB₂ : IsWeightedBoundaryForm D p γ₂ a₂ (fun _ => 1) B) :
    actualSingularDataForm (toSourceDomain D) hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁=
      actualSingularDataForm (toSourceDomain D) hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ := by
  obtain ⟨A₁,hA₁,h₁⟩ := native_singular_form_of_pure_weighted_boundary_form
    D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ B hB₁
  obtain ⟨A₂,hA₂,h₂⟩ := native_singular_form_of_pure_weighted_boundary_form
    D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ B hB₂
  exact h₁.symm.trans
    ((nativeBoundaryH12FormPullback_atlas_independent D A₁ A₂ B hA₁ hA₂).trans h₂)

end PalomarPaper
end
