module
public import NewtonianDominatedColumns
import Mathlib.Tactic

/-! Converts the literal power bound into the actual Newtonian domination,
with the correct Euclidean normalization, then derives integrable columns and
uniform quadratic ball mass. No column-L1 hypothesis is supplied.
New AI proof Codex AI; PDEAtlas/Mathlib Apache-2.0 reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric PotentialTheory PDE.Analysis
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem newtonian_absolute_power_normalization
    (hn : 3≤n) (C : ℝ) (x : E) :
    C/‖x‖^(n-2) =
      (C*(((n : ℝ)-2)*(n : ℝ)*unitBallVolume n))*
        |fundamentalSolution n x| := by
  let a : ℝ := ((n : ℝ)-2)*(n : ℝ)*unitBallVolume n
  have hnR : (3 : ℝ)≤n := by exact_mod_cast hn
  have ha : 0<a := by
    dsimp [a]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (unitBallVolume_pos n)
  rw [fundamentalSolution_of_three_le hn,
    abs_of_nonneg (by positivity : (0 : ℝ)≤1/(((n : ℝ)-2)*(n : ℝ)*unitBallVolume n*‖x‖^(n-2)))]
  change C/‖x‖^(n-2) = (C*a)*(1/(a*‖x‖^(n-2)))
  calc
    C/‖x‖^(n-2) = (a*C)/(a*‖x‖^(n-2)) :=
      (mul_div_mul_left C (‖x‖^(n-2)) ha.ne').symm
    _ = (C*a)*(1/(a*‖x‖^(n-2))) := by
      rw [mul_comm a C]
      simp only [div_eq_mul_inv,one_mul]

theorem exists_uniform_power_dominated_column_mass
    (hn : 3≤n) :
    ∃ M : ℝ,0≤M ∧ ∀ (q : E) (R : ℝ) (f : E → ℝ) (C : ℝ),0≤C →
      ContinuousOn f (ball q R \ {q}) →
      (∀ x∈ball q R,x≠q → |f x|≤C/dist x q^(n-2)) →
      ∀ r : ℝ,0<r → r≤R →
        IntegrableOn f (ball q r) ∧
        (∫ x in ball q r,|f x|)≤C*M*r^2 := by
  obtain ⟨I,hI,hMain⟩ := exists_uniform_newtonian_dominated_column_mass hn
  let a : ℝ := ((n : ℝ)-2)*(n : ℝ)*unitBallVolume n
  have ha : 0<a := by
    dsimp [a]
    have hnR : (3 : ℝ)≤n := by exact_mod_cast hn
    exact mul_pos (mul_pos (by linarith) (by linarith)) (unitBallVolume_pos n)
  refine ⟨a*I,mul_nonneg ha.le hI,fun q R f C hC hf hpow r hr hrR => ?_⟩
  have hb (x : E) (hx : x∈ball q R) (hxq : x≠q) :
      |f x|≤(C*a)*|fundamentalSolution n (x-q)| := by
    have he := newtonian_absolute_power_normalization hn C (x-q)
    rw [← he]
    simpa only [dist_eq_norm] using hpow x hx hxq
  obtain ⟨hint,hbound⟩ := hMain q R f (C*a) (mul_nonneg hC ha.le) hf hb r hr hrR
  refine ⟨hint,?_⟩
  exact hbound.trans_eq (by ring)

end WeightedCalderon.DistributionRegularity
