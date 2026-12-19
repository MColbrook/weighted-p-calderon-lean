module
public import Proof.CalderonN.EllipticCalculus
public import Proof.CalderonPatch.NativeBoundaryLayerCoefficients
/-! Dimension-free conductivity principal metric and exact extra drift.
The genuine metric A^{-1} works also in dimension two. Its inverse is
literally A; the full conductivity divergence operator is its actual
metric Laplacian plus an explicitly computed smooth first-order field.
No determinant exponent, operator identity or symbol certificate is assumed.
Codex AI; attributed pinned metric/coordinate calculus and Mathlib reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonN.Elliptic CalderonPatch
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def matrixPrincipalMetric (A : MetricField n) : MetricField n := fun x => (A x)⁻¹

def matrixFirstOrderCoefficient (A : MetricField n) (x : X n) (j : I n) : ℝ :=
  ∑ i : I n,coordDeriv i (fun z => A z i j) x

def matrixMetricExtraDrift (A : MetricField n) (x : X n) (j : I n) : ℝ :=
  matrixFirstOrderCoefficient A x j-laplaceFirstCoeff (matrixPrincipalMetric A) x j

theorem matrixPrincipalMetric_smooth
    (A : MetricField n) (hA : SmoothMetric univ A) :
    SmoothMetric univ (matrixPrincipalMetric A) := by
  exact ⟨fun i j => contDiffOn_metric_inv_entry hA i j,
    fun x hx => (hA.2 x hx).inv⟩

theorem matrixPrincipalMetric_inverse
    (A : MetricField n) (hA : SmoothMetric univ A) (x : X n) :
    (matrixPrincipalMetric A x)⁻¹=A x := by
  exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hA.2 x (mem_univ _)).det_pos.ne')

theorem matrixFirstOrderCoefficient_contDiff
    (A : MetricField n) (hA : SmoothMetric univ A) (j : I n) :
    ContDiff ℝ ∞ (fun x => matrixFirstOrderCoefficient A x j) := by
  exact ContDiff.sum (fun i _ => contDiff_pd (contDiffOn_univ.mp (hA.1 i j)))

theorem matrixMetricExtraDrift_contDiff
    (A : MetricField n) (hA : SmoothMetric univ A) (j : I n) :
    ContDiff ℝ ∞ (fun x => matrixMetricExtraDrift A x j) := by
  exact (matrixFirstOrderCoefficient_contDiff A hA j).sub
    (contDiffOn_univ.mp (by
      unfold laplaceFirstCoeff
      exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ =>
        (contDiffOn_metric_inv_entry (matrixPrincipalMetric_smooth A hA) i k).mul
          (contDiffOn_christoffel isOpen_univ (matrixPrincipalMetric_smooth A hA) j i k)).neg))

theorem actual_matrix_Lop_principal_first_order
    (A : MetricField n) (hA : SmoothMetric univ A)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (x : X n) :
    Lop (fun i j z => A z i j) f x=
      (∑ i : I n,∑ j : I n,A x i j*coordDeriv i (coordDeriv j f) x)+
      ∑ j : I n,matrixFirstOrderCoefficient A x j*coordDeriv j f x := by
  have hRow (i : I n) :
      pd i (fun z => ∑ j : I n,A z i j*pd j f z) x=
        ∑ j : I n,(pd i (fun z => A z i j) x*pd j f x+
          A x i j*pd i (pd j f) x) := by
    rw [pd_sum (fun j => (contDiffOn_univ.mp (hA.1 i j)).mul (contDiff_pd hf))]
    apply Finset.sum_congr rfl
    intro j _
    exact pd_mul (contDiffOn_univ.mp (hA.1 i j)) (contDiff_pd hf) x
  unfold Lop
  simp_rw [hRow]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : I n =>
    pd i (fun z => A z i j) x*pd j f x)]
  simp only [matrixFirstOrderCoefficient,Finset.sum_mul,pd]
  ring

theorem actual_matrix_Lop_eq_metric_laplace_add_drift
    (A : MetricField n) (hA : SmoothMetric univ A)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (x : X n) :
    Lop (fun i j z => A z i j) f x=
      laplace (matrixPrincipalMetric A) f x+
        ∑ j : I n,matrixMetricExtraDrift A x j*coordDeriv j f x := by
  have hLap : laplace (matrixPrincipalMetric A) f x=
      (∑ i : I n,∑ j : I n,A x i j*coordDeriv i (coordDeriv j f) x)+
      ∑ j : I n,laplaceFirstCoeff (matrixPrincipalMetric A) x j*coordDeriv j f x := by
    rw [←coordinateElliptic_eq_laplace]
    simp only [coordinateElliptic,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,
      CalderonN.chartDerivativeWord,List.foldr_cons,List.foldr_nil,
      matrixPrincipalMetric_inverse A hA]
  rw [actual_matrix_Lop_principal_first_order A hA f hf x,hLap]
  simp only [matrixMetricExtraDrift,sub_mul,Finset.sum_sub_distrib]
  ring

end WeightedCalderon.DistributionRegularity
