module
public import QuantitativePoleCutoff
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Actual uniform first two jets of r*phi*chi_{q,r} when phi(q)=0.
The cancelled value is proved by the mean-value theorem; the full bilinear
Leibniz estimate, exact cutoff scaling and support zero germs give the bound
on ALL ambient points. No derivative/regularity conclusion is assumed.
New AI proof Codex AI; attributed Mathlib and cutoff tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem poleCutoff_flat_product_scale_le
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (j i : ℕ) (hj : j ≤ 2) (hi : i ≤ j) :
    r*(if i=0 then B*r else B)*(r⁻¹)^(j-i) ≤ B := by
  have hRB : r*B ≤ B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 hB
  have hBR : B*r ≤ B := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 hB
  interval_cases j
  · have hi0 : i=0 := by omega
    subst i
    simp only [eq_self_iff_true,ite_true,Nat.sub_self,pow_zero,mul_one]
    change r*(B*r) ≤ B
    calc
      r*(B*r) = B*r^2 := by ring
      _ ≤ B*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1 : r^2 ≤ 1) hB
      _ = B := mul_one _
  · rcases (by omega : i=0 ∨ i=1) with rfl | rfl
    · simp only [eq_self_iff_true,ite_true,Nat.sub_zero,pow_one]
      change r*(B*r)*r⁻¹ ≤ B
      have he : r*(B*r)*r⁻¹ = B*r := by field_simp [hr.ne'] <;> ring
      exact he.le.trans hBR
    · simpa only [if_neg (by decide : (1 : ℕ) ≠ 0),Nat.sub_self,pow_zero,mul_one] using hRB
  · rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl | rfl | rfl
    · change r*(B*r)*(r⁻¹)^2 ≤ B
      exact le_of_eq (by field_simp [hr.ne'] <;> ring)
    · simp only [if_neg (by decide : (1 : ℕ) ≠ 0),Nat.reduceSub,pow_one]
      exact le_of_eq (by field_simp [hr.ne'] <;> ring)
    · simpa only [if_neg (by decide : (2 : ℕ) ≠ 0),Nat.sub_self,pow_zero,mul_one] using hRB

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem poleCutoff_zero_value_scaled_product_jets
    (beta : E → ℝ) (hb : ContDiff ℝ ∞ beta)
    (hbs : tsupport beta ⊆ closedBall (0 : E) 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hCb : ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j beta x‖ ≤ C)
    (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (B : ℝ) (hB : 0 ≤ B)
    (hBp : ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j phi x‖ ≤ B)
    (q : E) (hpq : phi q = 0)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (j : ℕ) (hj : j ≤ 2) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => r*(phi y*poleCutoff beta q r y)) x‖ ≤ 4*C*B := by
  let kappa : E → ℝ := poleCutoff beta q r
  have hk : ContDiff ℝ ∞ kappa := poleCutoff_contDiff beta hb q r
  have hks : tsupport kappa ⊆ closedBall q r := poleCutoff_tsupport beta hbs q r hr
  have hCB : 0 ≤ B*C := mul_nonneg hB hC
  change ‖iteratedFDeriv ℝ j (fun y => r*(phi y*kappa y)) x‖ ≤ 4*C*B
  by_cases hx : x ∈ closedBall q r
  · have hDf (z : E) : ‖fderiv ℝ phi z‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_one] using hBp 1 (by norm_num) z
    have hMean : ‖phi x-phi q‖ ≤ B*‖x-q‖ :=
      (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hphi.contDiffAt.differentiableAt (by simp))
        (fun z _ => hDf z) (mem_univ q) (mem_univ x)
    have hPhi0 : ‖phi x‖ ≤ B*r := by
      rw [hpq,sub_zero] at hMean
      exact hMean.trans (mul_le_mul_of_nonneg_left
        (by simpa only [mem_closedBall,dist_eq_norm] using hx) hB)
    have hScale :
        ‖iteratedFDeriv ℝ j (fun y => r*(phi y*kappa y)) x‖ =
          r*‖iteratedFDeriv ℝ j (fun y => phi y*kappa y) x‖ := by
      change ‖iteratedFDeriv ℝ j (r • (fun y => phi y*kappa y)) x‖ = _
      rw [iteratedFDeriv_const_smul_apply (a := r) (x := x)
        (((hphi.mul hk).of_le (by simp) :
          ContDiff ℝ j (fun y => phi y*kappa y)).contDiffAt),
        norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [hScale]
    have hMul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hphi hk x (n := j) (by simp)
    have hTerm (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
        r*((j.choose i : ℝ)*‖iteratedFDeriv ℝ i phi x‖*
          ‖iteratedFDeriv ℝ (j-i) kappa x‖) ≤ (j.choose i : ℝ)*B*C := by
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hi2 : i ≤ 2 := hij.trans hj
      have hji : j-i ≤ 2 := (Nat.sub_le _ _).trans hj
      let A : ℝ := if i=0 then B*r else B
      have hA : 0 ≤ A := by dsimp only [A]; split_ifs <;> positivity
      have hp : ‖iteratedFDeriv ℝ i phi x‖ ≤ A := by
        by_cases hi0 : i=0
        · subst i
          simpa only [A,if_pos rfl,norm_iteratedFDeriv_zero] using hPhi0
        · simpa only [A,if_neg hi0] using hBp i hi2 x
      have hc : ‖iteratedFDeriv ℝ (j-i) kappa x‖ ≤ C*(r⁻¹)^(j-i) :=
        poleCutoff_norm_iteratedFDeriv_le beta hb C hCb q r hr (j-i) hji x
      calc
        _ ≤ r*((j.choose i : ℝ)*A*(C*(r⁻¹)^(j-i))) := by
          gcongr <;> first | exact hp | exact hc | assumption | positivity
        _ = ((j.choose i : ℝ)*C)*(r*A*(r⁻¹)^(j-i)) := by ring
        _ ≤ ((j.choose i : ℝ)*C)*B :=
          mul_le_mul_of_nonneg_left
            (poleCutoff_flat_product_scale_le B r hB hr hr1 j i hj hij)
            (mul_nonneg (Nat.cast_nonneg _) hC)
        _ = (j.choose i : ℝ)*B*C := by ring
    have hChoose : (∑ i ∈ Finset.range (j+1),(j.choose i : ℝ)) ≤ 4 := by
      interval_cases j <;> norm_num [Finset.sum_range_succ]
    calc
      r*‖iteratedFDeriv ℝ j (fun y => phi y*kappa y) x‖ ≤
          r*(∑ i ∈ Finset.range (j+1),(j.choose i : ℝ)*
            ‖iteratedFDeriv ℝ i phi x‖*‖iteratedFDeriv ℝ (j-i) kappa x‖) :=
        mul_le_mul_of_nonneg_left hMul hr.le
      _ = ∑ i ∈ Finset.range (j+1),r*((j.choose i : ℝ)*
          ‖iteratedFDeriv ℝ i phi x‖*‖iteratedFDeriv ℝ (j-i) kappa x‖) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (j+1),(j.choose i : ℝ)*B*C :=
        Finset.sum_le_sum hTerm
      _ = (∑ i ∈ Finset.range (j+1),(j.choose i : ℝ))*(B*C) := by
        simp only [Finset.sum_mul,mul_assoc]
      _ ≤ 4*(B*C) := mul_le_mul_of_nonneg_right hChoose hCB
      _ = 4*C*B := by ring
  · have hk0 : kappa =ᶠ[nhds x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hks h))
    have hz : (fun y => r*(phi y*kappa y)) =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hk0] with y hy
      simpa only [Pi.zero_apply,hy,mul_zero]
    have he := (hz.iteratedFDeriv ℝ j).eq_of_nhds
    rw [he]
    change ‖iteratedFDeriv ℝ j (0 : E → ℝ) x‖ ≤ 4*C*B
    rw [iteratedFDeriv_zero]
    simpa only [Pi.zero_apply,norm_zero] using
      (show (0 : ℝ) ≤ 4*C*B by positivity)

end WeightedCalderon.DistributionRegularity
