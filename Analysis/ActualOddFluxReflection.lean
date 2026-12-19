module
public import ActualOddHalfspaceTest
public import NativeOddH10Reflection
public import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.FirstOrder.IntegralIdentities
import Mathlib.Tactic

/-! Genuine reflection of a divergence-free L2 flux.
All upper-halfspace H10 tests are retained. The proof CONSTRUCTS the actual
odd test with zero geometric trace, uses the real even/odd integral identities,
and obtains the whole-space distributional equation. No reflected equation
is assumed. Pinned PDEAtlas Team Apache-2.0 reflection/trace/Sobolev proofs
and Mathlib L2 inner products are reused. New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def nativeOddFluxReflection {n : ℕ} [Fact (0 < n)]
    (Q : Fin n → DerivLp n 2 (HalfSpace.upper n)) (i : Fin n) :
    DerivLp n 2 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  if i = PDE.Common.lastIndex (n := n) then
    HalfSpace.evenExtendLp (n := n) (p := 2) (Q i)
  else HalfSpace.oddExtendLp (n := n) (p := 2) (Q i)

theorem actual_reflected_flux_gradient_integral {n : ℕ} [Fact (0 < n)]
    (Q : Fin n → DerivLp n 2 (HalfSpace.upper n))
    (phi : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
    (∑ i, ∫ x, nativeOddFluxReflection Q i x *
      (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ (EuclideanSpace.single i (1 : ℝ)) phi) x
        ∂domainMeasure n Set.univ) =
    ∑ i, ∫ x, Q i x *
      (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ (EuclideanSpace.single i (1 : ℝ))
        (SobolevSpace.Extension.GraphSpace.HalfSpace.oddPartTestFunction (n := n) phi)) x
        ∂domainMeasure n (HalfSpace.upper n) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = PDE.Common.lastIndex (n := n)
  · subst i
    simp only [nativeOddFluxReflection, ite_true]
    refine (SobolevSpace.Extension.GraphSpace.HalfSpace.integral_evenExtendLp_mul_testFunction
      (n := n) (p := 2) (Q (PDE.Common.lastIndex (n := n)))
      (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
        (EuclideanSpace.single (PDE.Common.lastIndex (n := n)) (1 : ℝ)) phi)).trans ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => congrArg (fun a : ℝ => Q _ x * a)
      (SobolevSpace.Extension.GraphSpace.HalfSpace.lineDerivCLM_oddPartTestFunction_last
        (n := n) phi x).symm
  · simp only [nativeOddFluxReflection, if_neg hi]
    refine (SobolevSpace.Extension.GraphSpace.HalfSpace.integral_oddExtendLp_mul_testFunction
      (n := n) (p := 2) (Q i)
      (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
        (EuclideanSpace.single i (1 : ℝ)) phi)).trans ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => congrArg (fun a : ℝ => Q i x * a)
      (SobolevSpace.Extension.GraphSpace.HalfSpace.lineDerivCLM_oddPartTestFunction_of_ne_last
        (n := n) i hi phi x).symm

theorem actual_reflected_flux_distribution_identity {m : ℕ} [Fact (0 < m+1)]
    (Q : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hQ : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      ∑ i, ⟪Q i, derivCoordCLM i v⟫_ℝ = 0)
    (phi : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤) :
    (∑ i, ∫ x, nativeOddFluxReflection Q i x *
      (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ (EuclideanSpace.single i (1 : ℝ)) phi) x
        ∂domainMeasure (m+1) Set.univ) = 0 := by
  rw [actual_reflected_flux_gradient_integral]
  let psi := SobolevSpace.Extension.GraphSpace.HalfSpace.oddPartTestFunction (n := m+1) phi
  let V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
    ⟨mkWkpSpaceOnOfContDiff (n := m+1) (k := 1) (p := (2 : ENNReal))
      (Ω := HalfSpace.upper (m+1)) psi.toFun psi.contDiff psi.hasCompactSupport,
      actual_odd_test_upper_mem_H10 phi⟩
  have hEqual : (∑ i, ∫ x, Q i x *
      (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ (EuclideanSpace.single i (1 : ℝ)) psi) x
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) =
      ∑ i, ⟪Q i, derivCoordCLM i V⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro i _
    have hd := mkWkpSpaceOnOfContDiff_apply_ae (n := m+1) (k := 1) (p := (2 : ENNReal))
      (Ω := HalfSpace.upper (m+1)) psi.toFun psi.contDiff psi.hasCompactSupport
      (singleDerivIndex (m+1) i)
    have hdV : (derivCoordCLM i V : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ (EuclideanSpace.single i (1 : ℝ)) psi) := by
      have hCoord : (derivCoordCLM i V : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
            fun x => PDE.partialDeriv i psi.toFun x := by
        simpa only [V, derivCoordCLM_apply, singleDerivIndex_toList, PDE.iteratedPartialDeriv]
          using hd
      filter_upwards [hCoord] with x hx
      rw [hx, _root_.TestFunction.lineDerivCLM_apply_of_le (by simp)]
      change fderiv ℝ psi.toFun x (EuclideanSpace.single i 1) =
        lineDeriv ℝ psi.toFun x (EuclideanSpace.single i 1)
      have hdif : DifferentiableAt ℝ psi.toFun x :=
        psi.contDiff.contDiffAt.differentiableAt (by simp)
      exact hdif.lineDeriv_eq_fderiv.symm
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hdV] with x hx
    rw [Real.inner_apply, hx]
  exact hEqual.trans (hQ V)

end WeightedCalderon.CriticalRegularity
