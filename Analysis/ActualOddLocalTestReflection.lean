module
public import ActualOddFluxReflection
public import NativeEvenReflectionCalculus
import Mathlib.Tactic

/-! Local signed flux reflection on a genuine boundary-centred ball.
The original equation is needed only for smooth compact tests supported in that
ball with zero flat-boundary value. The constructed odd test has this actual
support and boundary value. Thus no global halfspace PDE is silently inferred
from an equation valid only near a cutoff core.
Pinned PDEAtlas true reflection/test identities and Mathlib support closures
are reused with attribution. New local assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem tsupport_actual_odd_test_subset_boundary_ball
    {m : ℕ} [Fact (0 < m+1)]
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P ∈ HalfSpace.boundary (m+1))
    (R : ℝ)
    (φ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hφ : tsupport φ.toFun ⊆ ball P R) :
    tsupport (SobolevSpace.Extension.GraphSpace.HalfSpace.oddPartTestFunction
      (n := m+1) φ).toFun ⊆ ball P R := by
  classical
  let ψ := SobolevSpace.Extension.GraphSpace.HalfSpace.oddPartTestFunction (n := m+1) φ
  let S : Set (EuclideanSpace ℝ (Fin (m+1))) :=
    tsupport φ.toFun ∪ HalfSpace.reflect (m+1) ⁻¹' tsupport φ.toFun
  have hS : IsClosed S :=
    (isClosed_tsupport φ.toFun).union
      ((isClosed_tsupport φ.toFun).preimage
        (HalfSpace.reflectLinearIsometryEquiv (n := m+1)).continuous)
  have hs : Function.support ψ.toFun ⊆ S := by
    intro x hx
    by_contra hn
    have hleft : x ∉ tsupport φ.toFun := fun h => hn (Or.inl h)
    have hright : HalfSpace.reflect (m+1) x ∉ tsupport φ.toFun :=
      fun h => hn (Or.inr h)
    have h0 : φ.toFun x = 0 := image_eq_zero_of_notMem_tsupport hleft
    have h1 : φ.toFun (HalfSpace.reflect (m+1) x) = 0 :=
      image_eq_zero_of_notMem_tsupport hright
    apply hx
    change ψ.toFun x = 0
    rw [SobolevSpace.Extension.GraphSpace.HalfSpace.oddPartTestFunction_toFun]
    simp only [Pi.sub_apply,Function.comp_apply,h0,h1,sub_self]
  have hts : tsupport ψ.toFun ⊆ S := closure_minimal hs hS
  intro x hx
  rcases hts hx with h | h
  · exact hφ h
  · exact (native_reflect_mem_boundary_ball_iff P hP R x).mp (hφ h)

theorem actual_reflected_flux_local_distribution_identity
    {m : ℕ} [Fact (0 < m+1)]
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P ∈ HalfSpace.boundary (m+1))
    (R : ℝ) (Q : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hQ : ∀ ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤,
      tsupport ψ.toFun ⊆ ball P R →
      (∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) →
      (∑ i, ∫ x,Q i x *
        (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
          (EuclideanSpace.single i (1 : ℝ)) ψ) x
            ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) = 0)
    (φ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hφ : tsupport φ.toFun ⊆ ball P R) :
    (∑ i, ∫ x,nativeOddFluxReflection Q i x *
      (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
        (EuclideanSpace.single i (1 : ℝ)) φ) x
          ∂domainMeasure (m+1) Set.univ) = 0 := by
  rw [actual_reflected_flux_gradient_integral]
  apply hQ
  · exact tsupport_actual_odd_test_subset_boundary_ball P hP R φ hφ
  · intro x hx
    exact SobolevSpace.Extension.GraphSpace.HalfSpace.oddPartTestFunction_zero_on_boundary (n := m+1) φ hx

end WeightedCalderon.CriticalRegularity
