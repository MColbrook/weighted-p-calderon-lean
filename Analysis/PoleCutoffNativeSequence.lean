module
public import QuantitativePoleCutoff
public import NativePointMassFromShrinkingTests
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Actual fixed-profile native pole tests at explicit shrinking radii.
All support inclusions, compactness, plateau germs and convergence are derived.
No native test family or continuity certificate is supplied.
New AI proof Codex AI; attributed cutoff and Mathlib tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric TopologicalSpace
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem poleCutoff_eventually_one
    (beta : E → ℝ)
    (hbeta : beta =ᶠ[nhds (0 : E)] fun _ => (1 : ℝ))
    (q : E) (r : ℝ) :
    poleCutoff beta q r =ᶠ[nhds q] fun _ => (1 : ℝ) := by
  have ht : Tendsto (fun x : E => r⁻¹ • (x-q)) (nhds q) (nhds 0) := by
    have hcont : Continuous (fun x : E => r⁻¹ • (x-q)) := by fun_prop
    have h := hcont.tendsto q
    simpa only [sub_self,smul_zero] using h
  exact hbeta.comp_tendsto ht

theorem exists_native_poleCutoff_sequence
    (Ω : Opens E) (q : E) (R : ℝ) (hR : 0<R)
    (hBall : closedBall q R ⊆ (Ω : Set E))
    (beta : E → ℝ) (hb : ContDiff ℝ ∞ beta)
    (hbs : tsupport beta ⊆ closedBall (0 : E) 1)
    (hb1 : beta =ᶠ[nhds (0 : E)] fun _ => (1 : ℝ)) :
    ∃ r : ℕ → ℝ,∃ chi : ℕ → 𝓓(Ω,ℝ),
      Tendsto r atTop (nhds 0) ∧
      (∀ k,0<r k ∧ r k≤R) ∧
      (∀ k,(chi k : E → ℝ)=poleCutoff beta q (r k)) ∧
      (∀ k,(chi k : E → ℝ)=ᶠ[nhds q] fun _ => (1 : ℝ)) ∧
      ∀ k,tsupport (chi k : E → ℝ) ⊆ closedBall q (r k) := by
  let r (k : ℕ) : ℝ := R*(1/((k : ℝ)+1))
  have hr (k : ℕ) : 0<r k := by dsimp [r]; positivity
  have hrR (k : ℕ) : r k≤R := by
    have hN : 1≤(k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hInv : 1/((k : ℝ)+1)≤1 := (div_le_one (by positivity)).mpr hN
    simpa only [r,mul_one] using mul_le_mul_of_nonneg_left hInv hR.le
  have hrad : Tendsto r atTop (nhds 0) := by
    simpa only [r,mul_zero] using
      (tendsto_const_nhds (x := R)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let chi (k : ℕ) : 𝓓(Ω,ℝ) :=
    ⟨poleCutoff beta q (r k),poleCutoff_contDiff beta hb q (r k),
      poleCutoff_hasCompactSupport beta hbs q (r k) (hr k),
      (poleCutoff_tsupport beta hbs q (r k) (hr k)).trans
        ((closedBall_subset_closedBall (hrR k)).trans hBall)⟩
  refine ⟨r,chi,hrad,fun k => ⟨hr k,hrR k⟩,fun _ => rfl,?_,?_⟩
  · intro k
    exact poleCutoff_eventually_one beta hb1 q (r k)
  · intro k
    exact poleCutoff_tsupport beta hbs q (r k) (hr k)

end WeightedCalderon.DistributionRegularity
