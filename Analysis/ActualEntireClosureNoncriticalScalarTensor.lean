module
public import SmoothClosureAmbientExtension
public import ActualClosedDomainScalarGradientAgreement
public import ActualOriginalGradientSmoothTensorExtension

/-! ONE actual smooth scalar and actual original tensor on the ENTIRE closure.
Genuine relative infinity on the entire closed domain and actual noncriticality
construct a single ambient smooth scalar, with actual gradient agreement and a
true ambient noncritical room. The actual original weight then constructs a
global smooth SPD tensor equal to the literal original linearized tensor at
EVERY closure point. No ambient scalar/tensor extension certificate is assumed.
Codex AI; attributed actual smooth boundary scalar extension, local C1
gradient uniqueness and actual compact SPD extension are reused.
Original relative infinity remains explicit until the nonlinear bootstrap is
instantiated; this auxiliary result does not itself prove that bootstrap. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem exists_actual_noncritical_smooth_scalar_on_entire_original_closure
    (D : SmoothBoundedDomain (m+1))
    (F : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hRelative : ContDiffOn ℝ ∞ F (closure (D.carrier : Set X)))
    (hNoncritical : ∀ x∈closure (D.carrier : Set X),gradient F x≠0) :
    ∃ (O : Set X) (Ψ : X → ℝ),
      IsOpen O ∧ closure (D.carrier : Set X)⊆O ∧
      ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      EqOn Ψ F (closure (D.carrier : Set X)) ∧
      EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)) ∧
      ∀ x∈O,gradient Ψ x≠0 := by
  obtain ⟨Ψ,hΨ,hΨc,hΨSupport,hEq⟩ :=
    InterfaceGluing.exists_compact_ambient_smooth_scalar_on_entire_closure
      D univ isOpen_univ (subset_univ _) F hRelative
  have hGradientLocal :=
    actual_closed_domain_gradient_eq_of_local_C1_scalar_eq
      (D.carrier : Set X) univ D.carrier.isOpen isOpen_univ Ψ F
        (hΨ.of_le (by simp)) hF (fun x hx => hEq hx.1)
  have hGradient : EqOn (gradient Ψ) (gradient F)
      (closure (D.carrier : Set X)) := fun x hx =>
    hGradientLocal ⟨hx,mem_univ x⟩
  have hGradSmooth : ContDiff ℝ ∞ (gradient Ψ) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (hΨ.fderiv_right (m := ∞) (by simp))
  let O : Set X := {x | gradient Ψ x≠0}
  have hO : IsOpen O := isOpen_ne.preimage hGradSmooth.continuous
  have hClosureO : closure (D.carrier : Set X)⊆O := by
    intro x hx
    change gradient Ψ x≠0
    rw [hGradient hx]
    exact hNoncritical x hx
  exact ⟨O,Ψ,hO,hClosureO,hΨ,hΨc,hEq,hGradient,fun _ hx => hx⟩

theorem exists_actual_global_linearized_tensor_on_entire_original_closure
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (F : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hRelative : ContDiffOn ℝ ∞ F (closure (D.carrier : Set X)))
    (hNoncritical : ∀ x∈closure (D.carrier : Set X),gradient F x≠0) :
    ∃ (O V : Set X) (Ψ : X → ℝ)
      (A : CalderonN.MetricField (m+1)) (c : ℝ),
      IsOpen O ∧ closure (D.carrier : Set X)⊆O ∧
      ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      EqOn Ψ F (closure (D.carrier : Set X)) ∧
      EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)) ∧
      (∀ x∈O,gradient Ψ x≠0) ∧
      IsOpen V ∧ closure (D.carrier : Set X)⊆V ∧ V⊆O ∧
      CalderonN.SmoothMetric univ A ∧
      EqOn A (linearizedConductivity p γ (gradient F))
        (closure (D.carrier : Set X)) ∧
      0<c ∧
      (∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A x) c) ∧
      (∀ k : ℕ,SobolevSpace.Boundary.HasContDiffGraphBoundary k
        (D.carrier : Set X)) ∧
      ∀ (k : ℕ) (i j : Fin (m+1)),ContDiffUpToBoundary k
        (fun x => A x i j) (D.carrier : Set X) := by
  obtain ⟨O,Ψ,hO,hClosureO,hΨ,hΨc,hEq,hGradient,hNon⟩ :=
    exists_actual_noncritical_smooth_scalar_on_entire_original_closure
      D F hF hRelative hNoncritical
  obtain ⟨V,A,c,hV,hClosureV,hVO,hA,hMatch,hc,hEll,hGraph,hData⟩ :=
    exists_actual_global_linearized_tensor_near_compact_original_gradient
      D p hp γ hγ (gradient F) Ψ hΨ O hO hNon
        (fun x hx => hGradient hx.1)
        (closure (D.carrier : Set X)) D.bounded.isCompact_closure
        (Subset.refl _) hClosureO
  exact ⟨O,V,Ψ,A,c,hO,hClosureO,hΨ,hΨc,hEq,hGradient,hNon,hV,hClosureV,hVO,
    hA,(fun x hx => hMatch ⟨hx,hClosureV hx⟩),hc,hEll,hGraph,hData⟩

end WeightedCalderon.CriticalRegularity
