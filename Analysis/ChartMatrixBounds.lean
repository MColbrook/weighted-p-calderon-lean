module

public import ChartMatrixAlgebra
public import CompactChartGeometry
public import PDE.Elliptic.Regularity.Boundary.ChartWeakEquation

/-! Geometry-only budgets for the ACTUAL measurable Piola matrix.
The literal matrix equals the attributed pinned flattened principal matrix.
Its actual ellipticity is transported using the genuine inverse-Jacobian
floor and lower singular-value estimate. A direct finite coordinate sum
proves the entry bound with the actual n^2 factor. Compact geometry then
selects ONE positive lower/upper multiplier BEFORE every physical matrix,
state and ellipticity/entry budget. No coefficient smoothness or numerical
chart certificate is assumed. The source must still prove its actual
physical coefficient budgets (globally or on the real active set).
Reuse PDEAtlas Team Apache-2.0 chartDerivativeMatrix_eq_fderiv_apply and
matrixEllipticLowerBound_flattened, actual compact inverse derivative proofs,
and Mathlib norm/finite-sum order; Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem physicalPiolaMatrix_eq_flattened {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x))
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    physicalPiolaMatrix E B y i j=flattenedPrincipalCoefficient (inverseChartJacobianWeight E y)
      (chartDerivativeMatrix E (E.symm y)) (fun r s => B r s (E.symm y)) i j := by
  unfold physicalPiolaMatrix flattenedPrincipalCoefficient inverseChartJacobianWeight
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  rw [chartDerivativeMatrix_eq_fderiv_apply E hE (E.symm y) r i,
    chartDerivativeMatrix_eq_fderiv_apply E hE (E.symm y) s j]

 theorem physicalPiolaMatrix_elliptic_lower_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x))
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (y : EuclideanSpace ℝ (Fin n))
    (J0 α μ : ℝ) (hJ0 : 0 ≤ J0) (hJ : J0 ≤ inverseChartJacobianWeight E y) (hα : 0 ≤ α)
    (hB : MatrixEllipticLowerBound (fun r s => B r s (E.symm y)) α)
    (hD : HasGradientLowerBound (chartDerivativeMatrix E (E.symm y)) μ) :
    MatrixEllipticLowerBound (physicalPiolaMatrix E B y) (J0*α*μ^2) := by
  have heq : physicalPiolaMatrix E B y=flattenedPrincipalCoefficient (inverseChartJacobianWeight E y)
      (chartDerivativeMatrix E (E.symm y)) (fun r s => B r s (E.symm y)) :=
    funext fun i => funext fun j => physicalPiolaMatrix_eq_flattened E hE B y i j
  rw [heq]
  exact matrixEllipticLowerBound_flattened (inverseChartJacobianWeight E y) J0 α μ
    (chartDerivativeMatrix E (E.symm y)) (fun r s => B r s (E.symm y)) hJ0 hJ hα hB hD

 theorem physicalPiolaMatrix_entry_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (y : EuclideanSpace ℝ (Fin n))
    (J1 D0 Λ : ℝ) (hD0 : 0 ≤ D0) (hΛ : 0 ≤ Λ)
    (hJ : inverseChartJacobianWeight E y≤J1)
    (hD : ‖fderiv ℝ (fun x => E x) (E.symm y)‖≤D0)
    (hB : ∀ r s : Fin n,|B r s (E.symm y)|≤Λ) (i j : Fin n) :
    |physicalPiolaMatrix E B y i j|≤J1*(n : ℝ)^2*D0^2*Λ := by
  let T := fderiv ℝ (fun x => E x) (E.symm y)
  have hcoord (r k : Fin n) : |(T (EuclideanSpace.single r 1)) k|≤D0 := by
    have hc : |(T (EuclideanSpace.single r 1)) k|≤‖T (EuclideanSpace.single r 1)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (T (EuclideanSpace.single r 1)) k
    have ht : ‖T (EuclideanSpace.single r 1)‖≤‖T‖ := by
      simpa only [PiLp.norm_single,norm_one,mul_one] using T.le_opNorm (EuclideanSpace.single r 1)
    exact hc.trans (ht.trans hD)
  have hterm (r s : Fin n) :
      |(T (EuclideanSpace.single r 1)) i*B r s (E.symm y)*(T (EuclideanSpace.single s 1)) j|≤D0*Λ*D0 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hcoord r i) (hB r s) (abs_nonneg _) hD0)
      (hcoord s j) (abs_nonneg _) (mul_nonneg hD0 hΛ)
  have hsum : |∑ r : Fin n,∑ s : Fin n,(T (EuclideanSpace.single r 1)) i*B r s (E.symm y)*
      (T (EuclideanSpace.single s 1)) j|≤(n : ℝ)^2*D0^2*Λ := by
    calc
      _ ≤ ∑ r : Fin n,|∑ s : Fin n,(T (EuclideanSpace.single r 1)) i*B r s (E.symm y)*
          (T (EuclideanSpace.single s 1)) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin n,∑ s : Fin n,|(T (EuclideanSpace.single r 1)) i*B r s (E.symm y)*
          (T (EuclideanSpace.single s 1)) j| :=
        Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin n,∑ s : Fin n,D0*Λ*D0 :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hterm r s
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  change |inverseChartJacobianWeight E y*
    ∑ r : Fin n,∑ s : Fin n,(T (EuclideanSpace.single r 1)) i*B r s (E.symm y)*
      (T (EuclideanSpace.single s 1)) j|≤_
  rw [abs_mul,abs_of_nonneg (inverseChartJacobianWeight_nonneg E y)]
  calc
    _ ≤ inverseChartJacobianWeight E y*((n : ℝ)^2*D0^2*Λ) :=
      mul_le_mul_of_nonneg_left hsum (inverseChartJacobianWeight_nonneg E y)
    _ ≤ J1*((n : ℝ)^2*D0^2*Λ) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by ring

 theorem exists_actual_compact_chart_matrix_budgets {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hInv : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target) :
    ∃ κ M : ℝ,0 < κ ∧ 0 < M ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} (B : Fin n → Fin n → DerivLp n ∞ Ω)
        (α Λ : ℝ),0 ≤ α → 0 ≤ Λ →∀ y ∈ K,
        MatrixEllipticLowerBound (fun r s => B r s (E.symm y)) α →
        (∀ r s : Fin n,|B r s (E.symm y)|≤Λ) →
          MatrixEllipticLowerBound (physicalPiolaMatrix E B y) (κ*α) ∧
            ∀ i j : Fin n,|physicalPiolaMatrix E B y i j|≤M*Λ := by
  obtain ⟨J0,J1,D0,μ,hJ0,hJ1,hD0,hμ,hgeom⟩ :=
    exists_actual_compact_chart_geometry E hE hInv K hK hKt
  let κ : ℝ := J0*μ^2
  let M : ℝ := 1+J1*(n : ℝ)^2*D0^2
  have hκ : 0 < κ := by dsimp [κ];positivity
  have hM : 0 < M := by dsimp [M];positivity
  refine ⟨κ,M,hκ,hM,?_⟩
  intro Ω B α Λ hα hΛ y hy hB hCap
  obtain ⟨hJl,hJu,hDf,hSing⟩ := hgeom y hy
  constructor
  · have hl := physicalPiolaMatrix_elliptic_lower_bound E hE B y J0 α μ hJ0.le hJl hα hB hSing
    have hc : J0*α*μ^2=κ*α := by dsimp [κ];ring
    simpa only [hc] using hl
  · intro i j
    have hu := physicalPiolaMatrix_entry_bound E B y J1 D0 Λ hD0.le hΛ hJu hDf hCap i j
    have hc : J1*(n : ℝ)^2*D0^2≤M := by dsimp [M];linarith
    exact hu.trans (mul_le_mul_of_nonneg_right hc hΛ)

end WeightedCalderon.CriticalRegularity
