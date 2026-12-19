module
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.LocalIntegrability
public import NativeDilationVolume
import Mathlib.Tactic

/-! Genuine Newtonian absolute mass on a shrinking Euclidean ball is a fixed
finite constant times r^2. Exact positive-dilation homogeneity, Haar Jacobians
and actual local integrability are proved/used; no radial integral or pole-mass
estimate is supplied. All n>=3 retained. New AI assembly Codex AI;
PDEAtlas and Mathlib Apache-2.0 ordinary-kernel and Haar proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace Metric PotentialTheory
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem newtonian_fundamentalSolution_positive_smul
    (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) (x : E) :
    fundamentalSolution n (r • x) =
      (r^(n-2))⁻¹ * fundamentalSolution n x := by
  rw [fundamentalSolution_of_three_le hn,fundamentalSolution_of_three_le hn,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow]
  simp only [one_div,mul_inv]
  ring

theorem exists_newtonian_absolute_mass_ball
    (hn : 3 ≤ n) :
    ∃ I : ℝ,0 ≤ I ∧ ∀ r : ℝ,0 < r →
      IntegrableOn (fun x : E => |fundamentalSolution n x|) (ball 0 r) ∧
      (∫ x in ball (0 : E) r,|fundamentalSolution n x|) = r^2*I := by
  let I : ℝ := ∫ x in ball (0 : E) 1,|fundamentalSolution n x|
  have hI : 0 ≤ I := integral_nonneg (fun x => abs_nonneg _)
  refine ⟨I,hI,?_⟩
  intro r hr
  have hIntClosed : IntegrableOn (fundamentalSolution n) (closedBall (0 : E) r) :=
    (locallyIntegrable_fundamentalSolution n).integrableOn_isCompact
      (isCompact_closedBall _ _)
  have hInt : IntegrableOn (fun x : E => |fundamentalSolution n x|) (ball 0 r) := by
    simpa only [IntegrableOn,Real.norm_eq_abs] using (hIntClosed.mono_set ball_subset_closedBall).norm
  refine ⟨hInt,?_⟩
  let S : Opens E := ⟨ball 0 r,isOpen_ball⟩
  let B : Opens E := ⟨ball 0 1,isOpen_ball⟩
  have hDomain : nativeDilatedDomain S r = B := by
    ext x
    change r • x ∈ ball (0 : E) r ↔ x ∈ ball (0 : E) 1
    rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    constructor
    · intro hx
      by_contra h
      have hm := mul_nonneg hr.le (sub_nonneg.mpr (not_lt.mp h))
      nlinarith
    · intro hx
      have hm := mul_pos hr (sub_pos.mpr hx)
      nlinarith
  have hJac := native_dilated_domain_integral S r hr
    (fun x : E => |fundamentalSolution n x|)
  rw [hDomain] at hJac
  change (∫ x in ball (0 : E) 1,|fundamentalSolution n (r • x)|) =
    (r^n)⁻¹ * (∫ x in ball (0 : E) r,|fundamentalSolution n x|) at hJac
  have hScale (x : E) : |fundamentalSolution n (r • x)| =
      (r^(n-2))⁻¹ * |fundamentalSolution n x| := by
    rw [newtonian_fundamentalSolution_positive_smul hn r hr,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  have hUnit : (∫ x in ball (0 : E) 1,|fundamentalSolution n (r • x)|) =
      (r^(n-2))⁻¹ * I := by
    simp_rw [hScale]
    rw [integral_const_mul]
  have hPow : r^n = r^(n-2)*r^2 := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (∫ x in ball (0 : E) r,|fundamentalSolution n x|) =
        r^n * (∫ x in ball (0 : E) 1,|fundamentalSolution n (r • x)|) := by
      rw [hJac]
      field_simp [hr.ne']
    _ = r^n * ((r^(n-2))⁻¹ * I) := by rw [hUnit]
    _ = r^2*I := by
      rw [hPow]
      field_simp [hr.ne']

end WeightedCalderon.DistributionRegularity
