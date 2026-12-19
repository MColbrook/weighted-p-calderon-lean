module
public import ActualSmoothDomainPrescribedGradientHolderTransport
public import ChartMatrixBounds
public import CompactTensorEllipticity
import Mathlib.Tactic
/-! Genuine compact budgets for smooth physical coefficients in a smooth chart.
The actual flattened matrix gets its Holder bounds from compact C1 calculus.
Its ellipticity is derived from compact physical positivity and the actual
inverse-Jacobian/singular-value bounds. No transformed regularity or ellipticity
certificate is supplied. Attributed PDEAtlas chart calculus and pinned compact
SPD proof are reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_matrix_posDef_of_positive_lower_bound
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (hα : 0<α)
    (hSym : ∀ i j,A i j=A j i)
    (hEll : ∀ ξ : Fin n → ℝ,
      α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j*ξ j*ξ i) :
    A.PosDef := by
  classical
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · ext i j
    simpa only [Matrix.conjTranspose_apply,star_trivial] using hSym j i
  · intro ξ hξ
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
    have hi0 : ξ i≠0 := by simpa only [Pi.zero_apply] using hi
    have hSquare : (ξ i)^2 ≤ ∑ j : Fin n,(ξ j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ i)
    have hSum : 0<∑ j : Fin n,ξ j*ξ j := by
      simpa only [pow_two] using lt_of_lt_of_le (sq_pos_of_ne_zero hi0) hSquare
    have hPos := lt_of_lt_of_le (mul_pos hα hSum) (hEll ξ)
    convert hPos using 1
    simp only [star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring

theorem actual_flattened_smooth_metric_matrix_symmetric
    {n : ℕ} (E : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric univ g)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y i j=
      flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y j i := by
  have hSym (r s : Fin n) : g (E.symm y) r s=g (E.symm y) s r := by
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A s r)
      (hg.2 (E.symm y) (mem_univ _)).isHermitian
    simpa only [Matrix.conjTranspose_apply,star_trivial] using hh
  unfold flattenedPrincipalCoefficientAt flattenedPrincipalCoefficient
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  dsimp only
  rw [hSym s r]
  ring

theorem exists_actual_smooth_compact_chart_coefficient_budgets
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x))
    (hInv : ContDiff ℝ ∞ (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hKt : K⊆E.target)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric univ g)
    (γ : ℝ≥0) (hγ : γ≤1) :
    ∃ (α Λ : ℝ) (C : ℝ≥0),0<α ∧ 0≤Λ ∧
      (∀ i j,HolderOnWith C γ
        (fun y => flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y i j) K) ∧
      (∀ y∈K,Matrix.PosDef
        (flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y)) ∧
      (∀ y∈K,∀ i j,
        ‖flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y i j‖≤Λ) ∧
      ∀ y∈K,∀ ξ : Fin n → ℝ,
        α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,
          flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y i j*ξ j*ξ i := by
  classical
  letI : NeZero n := ⟨Nat.ne_of_gt (Fact.out : 0<n)⟩
  have hE1 : ContDiff ℝ 1 (fun x => E x) := hE.of_le (by simp)
  have hInv1 : ContDiff ℝ 1 (fun y => E.symm y) := hInv.of_le (by simp)
  have hE2 : ContDiff ℝ 2 (fun x => E x) := hE.of_le (by simp)
  have hInv2 : ContDiff ℝ 2 (fun y => E.symm y) := hInv.of_le (by simp)
  have hC1 (i j : Fin n) : ContDiffOn ℝ 1
      (fun y => flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y i j)
      E.target :=
    contDiffOn_flattenedPrincipalCoefficientAt_of_components E
      (fun x r s => g x r s)
      (contDiffOn_inverseChartJacobianWeight E hE1 hInv2)
      (fun r s => (contDiff_chartDerivativeMatrix_comp_symm E hE2 hInv1 r s).contDiffOn)
      hInv1 (fun r s => (contDiffOn_univ.mp (hg.1 r s)).of_le (by simp)) i j
  have hBudget : ∀ i j,∃ C M : ℝ≥0,
      HolderOnWith C γ
        (fun y => flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y i j) K ∧
      ∀ y∈K,‖flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y i j‖≤(M : ℝ) :=
    fun i j => exists_actual_holder_bound_of_compact_convex_C1 K hK hConv _
      ((hC1 i j).mono hKt) γ hγ
  choose HC HM hHC hHM using hBudget
  let C : ℝ≥0 := ∑ i,∑ j,HC i j
  let Λ : ℝ := ((∑ i,∑ j,HM i j : ℝ≥0) : ℝ)
  have hHCle (i j : Fin n) : HC i j≤C := by
    apply le_trans (Finset.single_le_sum (f := fun k : Fin n => HC i k)
      (fun k _ => show 0≤HC i k from zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k : Fin n => ∑ l,HC k l)
      (fun k _ => show 0≤(∑ l,HC k l : ℝ≥0) from zero_le) (Finset.mem_univ i)
  have hHMle (i j : Fin n) : (HM i j : ℝ)≤Λ := by
    have hh : HM i j≤∑ k,∑ l,HM k l := by
      apply le_trans (Finset.single_le_sum (f := fun k : Fin n => HM i k)
        (fun k _ => show 0≤HM i k from zero_le) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun k : Fin n => ∑ l,HM k l)
        (fun k _ => show 0≤(∑ l,HM k l : ℝ≥0) from zero_le) (Finset.mem_univ i)
    exact_mod_cast hh
  obtain ⟨J0,J1,D0,μ,hJ0,hJ1,hD0,hμ,hGeometry⟩ :=
    exists_actual_compact_chart_geometry E hE1 hInv1 K hK hKt
  obtain ⟨α0,hα0,hOriginal⟩ :=
    ConductivityMetric.exists_uniform_lower_of_global_smoothSPD_on_compact
      ((fun y => E.symm y) '' K) (hK.image hInv.continuous) g hg
  let α : ℝ := J0*α0*μ^2
  have hα : 0<α := by dsimp only [α]; positivity
  have hEll (y : EuclideanSpace ℝ (Fin n)) (hy : y∈K) :
      MatrixEllipticLowerBound
        (flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y) α := by
    obtain ⟨hJl,hJu,hDf,hSing⟩ := hGeometry y hy
    exact matrixEllipticLowerBound_flattened (inverseChartJacobianWeight E y)
      J0 α0 μ (chartDerivativeMatrix E (E.symm y)) (g (E.symm y))
      hJ0.le hJl hα0.le (hOriginal _ ⟨y,hy,rfl⟩) hSing
  have hEllSum (y : EuclideanSpace ℝ (Fin n)) (hy : y∈K) (ξ : Fin n → ℝ) :
      α*∑ i,ξ i*ξ i≤∑ i,∑ j,
        flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y i j*ξ j*ξ i := by
    have hh := hEll y hy ξ
    change α*(∑ i,ξ i*ξ i)≤principalEnergy
      (flattenedPrincipalCoefficientAt E (fun x r s => g x r s) y) ξ at hh
    convert hh using 1
    unfold principalEnergy
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  refine ⟨α,Λ,C,hα,NNReal.coe_nonneg _,fun i j => (hHC i j).mono_const (hHCle i j),
    ?_,fun y hy i j => (hHM i j y hy).trans (hHMle i j),hEllSum⟩
  intro y hy
  exact actual_matrix_posDef_of_positive_lower_bound _ α hα
    (actual_flattened_smooth_metric_matrix_symmetric E g hg y) (hEllSum y hy)

end WeightedCalderon.CriticalRegularity
