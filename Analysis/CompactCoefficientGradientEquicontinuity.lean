module
public import CompactCoefficientUniformScalarFamily

/-! Actual compact coefficient first-jet data construct an entire SAME-datum
solution selector with genuine closure-gradient equicontinuity. The selector
is made from ONE ambient scalar per weight/datum, so the actual derivative,
weak gradient and all-point closure trace are compatible. No solution modulus
or convergence certificate is an input. Only actual coefficient first-jet
continuous compact readings are needed. Codex AI;
attributed first-log source/uncapping, choice and Riesz/Holder proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_equicontinuous_scalar_Dirichlet_family_on_compact_first_jets
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (K : Set X) (hK : IsCompact K)
    (γ : X → Space n → ℝ)
    (hγ : ∀ x,SmoothPositiveWeight D.carrier (γ x))
    (hcoef : Continuous (fun x => smoothWeightClosureMap D (γ x) (hγ x)))
    (G : X → C(closure (D.carrier : Set (Space n)),Space n))
    (hG : Continuous G)
    (hGrep : ∀ x (y : closure (D.carrier : Set (Space n))),G x y=gradient (γ x) y) :
    ∃ U : K → SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) → Space n → ℝ,
      (∀ f,∃ a A B M : ℝ≥0,0<a ∧ a<1 ∧
        ∀ x,ContDiff ℝ 1 (U x f) ∧ HasCompactSupport (U x f) ∧
          HolderWith A a (fderiv ℝ (U x f)) ∧
          (∀ y,‖fderiv ℝ (U x f) y‖≤B) ∧
          (∀ y∈closure (D.carrier : Set (Space n)),‖U x f y‖≤M) ∧
          EqOn (U x f) (f : Space n → ℝ) (frontier (D.carrier : Set (Space n))) ∧
          IsWeakSolution D.carrier p (γ x) (U x f) (gradient (U x f)) ∧
          SameTrace D.carrier p (U x f) (f : Space n → ℝ)
            (gradient (U x f)) (gradient (f : Space n → ℝ)) ∧
          ∀ (u : Space n → ℝ) (g : Space n → Space n),
            IsWeakSolution D.carrier p (γ x) u g →
            SameTrace D.carrier p u (f : Space n → ℝ) g (gradient (f : Space n → ℝ)) →
            U x f=ᵐ[domainMeasure D.carrier]u ∧
            gradient (U x f)=ᵐ[domainMeasure D.carrier]g) ∧
      (∀ f,Equicontinuous (fun x (y : closure (D.carrier : Set (Space n))) =>
        gradient (U x f) y)) := by
  classical
  have hForall (f : SmoothTest (⊤ : TopologicalSpace.Opens (Space n))) :=
    exists_actual_uniform_scalar_solution_on_compact_coefficient_family
      D hn p hp K hK γ hγ hcoef G hG hGrep (f : Space n → ℝ) f.contDiff
  choose a A B M ha ha1 F hProps using hForall
  let U := fun (x : K) f => F f x
  refine ⟨U,?_,?_⟩
  · intro f
    exact ⟨a f,A f,B f,M f,ha f,ha1 f,hProps f⟩
  · intro f
    apply actual_holder_family_equicontinuous (A f) (a f) (ha f)
    intro x
    have hh := actual_gradient_holder_of_fderiv_holder (F f x) (A f) (a f) (hProps f x).2.2.1
    intro y z
    exact hh y z

end WeightedCalderon.CriticalRegularity
