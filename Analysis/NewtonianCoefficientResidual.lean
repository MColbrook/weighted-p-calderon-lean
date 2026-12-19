module
public import NewtonianKernelJetBounds
public import ScalarMatrixCompactAdjoint
public import Proof.CalderonN.CoordinateJets
import Mathlib.Tactic

/-! Genuine off-pole Newtonian divergence residual. Actual kernel jets and
quadratic coefficient / linear derivative cancellation construct one power cap
before all coefficient families and points. The final normal-chart application
must supply its already proved Taylor estimates, not a desired source law.
New AI proof Codex AI; attributed PDEAtlas/Mathlib/calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open PotentialTheory Set Filter CalderonN
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def newtonianCoefficientResidual
    (b : Fin n → Fin n → E → ℝ) (x : E) : ℝ :=
  scalarMatrixNegativeDivergence b (fundamentalSolution n) x

theorem newtonian_coefficient_residual_expansion
    (b : Fin n → Fin n → E → ℝ) (x : E) (hx : x≠0)
    (hb : ∀ i j,DifferentiableAt ℝ (b i j) x) :
    newtonianCoefficientResidual b x =
      -(∑ i : Fin n,∑ j : Fin n,
        (PDE.partialDeriv i (b i j) x * PDE.partialDeriv j (fundamentalSolution n) x+
          b i j x * PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) x)) := by
  have hf2 : ContDiffAt ℝ 2 (fundamentalSolution n) x :=
    (contDiffAt_fundamentalSolution n x hx).of_le (by simp)
  have hd (j : Fin n) : DifferentiableAt ℝ (PDE.partialDeriv j (fundamentalSolution n)) x :=
    (PDE.contDiffAt_partialDeriv 1 hf2 j).differentiableAt_one
  unfold newtonianCoefficientResidual scalarMatrixNegativeDivergence
  simp only [Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact PDE.partialDeriv_mul (hb i j) (hd j)

theorem exists_newtonian_coefficient_residual_power_bound
    (hn : 3≤n) :
    ∃ D : ℝ,0≤D ∧ ∀ (b : Fin n → Fin n → E → ℝ) (B : ℝ),0≤B →
      ∀ x : E,x≠0 →
      (∀ i j,DifferentiableAt ℝ (b i j) x) →
      (∀ i j,|b i j x|≤B*‖x‖^2) →
      (∀ i j,|PDE.partialDeriv i (b i j) x|≤B*‖x‖) →
      |newtonianCoefficientResidual b x|≤D*B/‖x‖^(n-2) := by
  obtain ⟨C1,hC1,hFirst⟩ := exists_newtonian_kernel_jet_bound hn 1
  obtain ⟨C2,hC2,hSecond⟩ := exists_newtonian_kernel_jet_bound hn 2
  refine ⟨(n : ℝ)^2*(C1+C2),by positivity,fun b B hB x hx hb hval hder => ?_⟩
  have hr : 0<‖x‖ := norm_pos_iff.mpr hx
  have hf : ContDiffAt ℝ ∞ (fundamentalSolution n) x :=
    contDiffAt_fundamentalSolution n x hx
  have hgrad (j : Fin n) :
      |PDE.partialDeriv j (fundamentalSolution n) x|≤C1/‖x‖^((n-2)+1) := by
    have hh := CalderonN.norm_iteratedFDeriv_coordDeriv_le hf j 0
    have hentry : |PDE.partialDeriv j (fundamentalSolution n) x|≤
        ‖iteratedFDeriv ℝ 1 (fundamentalSolution n) x‖ := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,CalderonN.coordDeriv,CalderonN.axis,
        PDE.partialDeriv] using hh
    exact hentry.trans (hFirst x hx)
  have hhess (i j : Fin n) :
      |PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) x|≤
        C2/‖x‖^((n-2)+2) := by
    have hh := CalderonN.norm_iteratedFDeriv_hessian_entry_le hf i j 0
    have hentry :
        |PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) x|≤
          ‖iteratedFDeriv ℝ 2 (fundamentalSolution n) x‖ := by
      have he : (fun y : E => CalderonN.hessian (fundamentalSolution n) y i j) =
          PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) := by
        funext y
        rfl
      rw [he] at hh
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh
    exact hentry.trans (hSecond x hx)
  have ht (i j : Fin n) :
      |PDE.partialDeriv i (b i j) x * PDE.partialDeriv j (fundamentalSolution n) x+
        b i j x * PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) x|≤
        B*(C1+C2)/‖x‖^(n-2) := by
    calc
      _ ≤ |PDE.partialDeriv i (b i j) x * PDE.partialDeriv j (fundamentalSolution n) x| + 
          |b i j x * PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) x| :=
        abs_add_le _ _
      _ = |PDE.partialDeriv i (b i j) x| * |PDE.partialDeriv j (fundamentalSolution n) x| + 
          |b i j x| * |PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) x| := by
        rw [abs_mul,abs_mul]
      _ ≤ (B*‖x‖)*(C1/‖x‖^((n-2)+1))+
          (B*‖x‖^2)*(C2/‖x‖^((n-2)+2)) :=
        add_le_add
          (mul_le_mul (hder i j) (hgrad j) (abs_nonneg _) (by positivity))
          (mul_le_mul (hval i j) (hhess i j) (abs_nonneg _) (by positivity))
      _ = B*(C1+C2)/‖x‖^(n-2) := by
        rw [pow_add,pow_add,pow_one]
        field_simp [hr.ne'] <;> ring
  rw [newtonian_coefficient_residual_expansion b x hx hb,abs_neg]
  calc
    _ ≤ ∑ i : Fin n,|∑ j : Fin n,
        (PDE.partialDeriv i (b i j) x * PDE.partialDeriv j (fundamentalSolution n) x+
          b i j x * PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n,∑ j : Fin n,
        |PDE.partialDeriv i (b i j) x * PDE.partialDeriv j (fundamentalSolution n) x+
          b i j x * PDE.partialDeriv i (PDE.partialDeriv j (fundamentalSolution n)) x| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n,∑ _j : Fin n,B*(C1+C2)/‖x‖^(n-2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ht i j))
    _ = (n : ℝ)^2*(C1+C2)*B/‖x‖^(n-2) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end WeightedCalderon.DistributionRegularity
