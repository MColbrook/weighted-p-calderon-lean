module
public import ActualOddHalfspaceTest
public import PDE.Elliptic.Variational.DivergenceForm
import Mathlib.Tactic

/-! Any genuine smooth compact global test with zero flat-boundary value yields
an actual upper-halfspace H10 graph, with its real scalar and derivative
representatives and exact L2 flux pairing. The geometric trace-kernel theorem
and equality of the two literal exponent presentations are used.
Reuses attributed PDEAtlas trace/density proofs and Mathlib calculus.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_zero_boundary_test_upper_mem_H10 {m : ℕ}
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hz : ∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) :
    mkWkpSpaceOnOfContDiff (n := m+1) (k := 1) (p := (2 : ENNReal))
      (Ω := HalfSpace.upper (m+1)) ψ.toFun ψ.contDiff ψ.hasCompactSupport ∈
        wkp0SubmoduleOn := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  let Ψ : GlobalTestFunction m := ⟨ψ,subset_univ _⟩
  have hlast : PDE.Common.lastIndex (n := m+1) = Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hz' : smoothBoundaryValue Ψ.1.toFun = 0 := by
    funext y
    change ψ.toFun (joinTangentialNormal (y,0)) = 0
    apply hz
    change (joinTangentialNormal (y,(0 : ℝ))) (PDE.Common.lastIndex (n := m+1)) = 0
    rw [hlast,joinTangentialNormal_last]
  have hm := global_test_upper_mem_Wkp0_of_zero_boundary (2 : ℝ) (by norm_num) Ψ hz'
  rw [globalTestFunctionToUpperW1pLinear_eq_mk] at hm
  exact smooth_supported_core_mem_congr_exponent (p := ENNReal.ofReal (2 : ℝ))
    (q := (2 : ENNReal)) (by norm_num) ψ.toFun ψ.contDiff ψ.hasCompactSupport hm

def actualUpperZeroBoundaryH10Test {m : ℕ}
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hz : ∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) :
    H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
  ⟨mkWkpSpaceOnOfContDiff (n := m+1) (k := 1) (p := (2 : ENNReal))
    (Ω := HalfSpace.upper (m+1)) ψ.toFun ψ.contDiff ψ.hasCompactSupport,
    actual_zero_boundary_test_upper_mem_H10 ψ hz⟩

theorem actualUpperZeroBoundaryH10Test_base_ae {m : ℕ}
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hz : ∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) :
    (wkpBaseCoordinateCLM (actualUpperZeroBoundaryH10Test ψ hz :
      WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] ψ.toFun := by
  have h := mkWkpSpaceOnOfContDiff_apply_ae (n := m+1) (k := 1) (p := (2 : ENNReal))
    (Ω := HalfSpace.upper (m+1)) ψ.toFun ψ.contDiff ψ.hasCompactSupport (baseIndex (m+1) 1)
  change ((mkWkpSpaceOnOfContDiff (n := m+1) (k := 1) (p := (2 : ENNReal))
    (Ω := HalfSpace.upper (m+1)) ψ.toFun ψ.contDiff ψ.hasCompactSupport :
      WkpAmbientOn (m+1) 1 2 (HalfSpace.upper (m+1))) (baseIndex (m+1) 1) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] ψ.toFun
  simpa only [baseIndex_toList,PDE.iteratedPartialDeriv] using h

theorem actualUpperZeroBoundaryH10Test_derivative_ae {m : ℕ}
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hz : ∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) (i : Fin (m+1)) :
    (derivCoordCLM i (actualUpperZeroBoundaryH10Test ψ hz) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
          (EuclideanSpace.single i (1 : ℝ)) ψ) := by
  have hd := mkWkpSpaceOnOfContDiff_apply_ae (n := m+1) (k := 1) (p := (2 : ENNReal))
    (Ω := HalfSpace.upper (m+1)) ψ.toFun ψ.contDiff ψ.hasCompactSupport (singleDerivIndex (m+1) i)
  have hCoord : (derivCoordCLM i (actualUpperZeroBoundaryH10Test ψ hz) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => PDE.partialDeriv i ψ.toFun x := by
    simpa only [actualUpperZeroBoundaryH10Test,derivCoordCLM_apply,
      singleDerivIndex_toList,PDE.iteratedPartialDeriv] using hd
  filter_upwards [hCoord] with x hx
  rw [hx,_root_.TestFunction.lineDerivCLM_apply_of_le (by simp)]
  change fderiv ℝ ψ.toFun x (EuclideanSpace.single i 1) =
    lineDeriv ℝ ψ.toFun x (EuclideanSpace.single i 1)
  have hdif : DifferentiableAt ℝ ψ.toFun x :=
    ψ.contDiff.contDiffAt.differentiableAt (by simp)
  exact hdif.lineDeriv_eq_fderiv.symm

theorem actual_upper_zero_boundary_test_flux_pairing {m : ℕ}
    (Q : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hz : ∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) :
    (∑ i, ⟪Q i,derivCoordCLM i (actualUpperZeroBoundaryH10Test ψ hz)⟫_ℝ) =
      ∑ i, ∫ x,Q i x *
        (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
          (EuclideanSpace.single i (1 : ℝ)) ψ) x
            ∂domainMeasure (m+1) (HalfSpace.upper (m+1)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actualUpperZeroBoundaryH10Test_derivative_ae ψ hz i] with x hx
  rw [Real.inner_apply,hx]

end WeightedCalderon.CriticalRegularity
