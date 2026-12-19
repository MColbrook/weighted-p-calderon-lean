module
public import ActualSmoothDomainPrescribedGradientHolderTransport
public import ChartMatrixAlgebra
public import PDE.Elliptic.Regularity.Boundary.ChartWeakEquation
public import PDE.Elliptic.Regularity.Boundary.ChartCoefficientRegularity
import Mathlib.Tactic
/-! The literal Piola transform of a Holder vector load has the SAME exponent.
The compact map, Jacobian and derivative budgets are derived from the genuine
smooth chart. Only the original force on the true compact physical set is
assumed Holder. Attributed chart calculus and actual finite Holder multiplication
are reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace SobolevSpace.GraphSpace SobolevSpace.WeakChangeOfVariables
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ENNReal ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_piola_vector_coordinate
    {n : ℕ} (E : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x))
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (piolaTransform E (fun x => WithLp.toLp 2 (fun j => f j x)) y) i=
      ∑ j,inverseChartJacobianWeight E y*
        chartDerivativeMatrix E (E.symm y) j i*f j (E.symm y) := by
  let T := fderiv ℝ (fun x => E x) (E.symm y)
  have hh := actual_linearMap_coordinate T (WithLp.toLp 2 (fun j => f j (E.symm y))) i
  change inverseChartJacobianWeight E y*
    (T (WithLp.toLp 2 (fun j => f j (E.symm y)))) i=_
  rw [hh,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [chartDerivativeMatrix_eq_fderiv_apply E hE (E.symm y) j i]
  change inverseChartJacobianWeight E y*
    (f j (E.symm y)*(T (EuclideanSpace.single j 1)) i)=_
  ring

theorem exists_actual_piola_vector_holder
    {n : ℕ} (E : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x))
    (hInv : ContDiff ℝ ∞ (fun y => E.symm y))
    (K S : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hKt : K⊆E.target) (hS : IsCompact S)
    (hMap : MapsTo (fun y => E.symm y) K S)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hf : ∀ j,HolderOnWith M γ (f j) S) :
    ∃ C : ℝ≥0,∀ i,HolderOnWith C γ
      (fun y => (piolaTransform E (fun x => WithLp.toLp 2 (fun j => f j x)) y) i) K := by
  have hE1 : ContDiff ℝ 1 (fun x => E x) := hE.of_le (by simp)
  have hInv1 : ContDiff ℝ 1 (fun y => E.symm y) := hInv.of_le (by simp)
  have hE2 : ContDiff ℝ 2 (fun x => E x) := hE.of_le (by simp)
  have hInv2 : ContDiff ℝ 2 (fun y => E.symm y) := hInv.of_le (by simp)
  let B (i j : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
    inverseChartJacobianWeight E y*chartDerivativeMatrix E (E.symm y) j i
  have hB (i j : Fin n) : ContDiffOn ℝ 1 (B i j) K :=
    ((contDiffOn_inverseChartJacobianWeight E hE1 hInv2).mul
      (contDiff_chartDerivativeMatrix_comp_symm E hE2 hInv1 j i).contDiffOn).mono hKt
  obtain ⟨C,hC⟩ := exists_actual_holder_matrix_pullback K S hK hConv hS
    (fun y => E.symm y) hInv1.contDiffOn hMap B hB f hγ0 hγ1 hf
  refine ⟨C,?_⟩
  intro i
  have heq : (fun y => (piolaTransform E
      (fun x => WithLp.toLp 2 (fun j => f j x)) y) i)=
      (fun y => ∑ j,B i j y*f j (E.symm y)) :=
    funext fun y => actual_piola_vector_coordinate E hE1 f y i
  rw [heq]
  exact hC i

end WeightedCalderon.CriticalRegularity
