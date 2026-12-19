module
public import SmoothCompactGlobalTaylor
import Mathlib.Tactic

/-! True moving-centre projected datum Taylor control and uniform affine values.
The own reference point is P*x for EACH interior centre x. The quadratic term
is K*||P||^2*r^2, so no fixed-face-centre O(R^2)/height loss occurs. Taylor
constants are constructed from the actual smooth compact datum. Only the actual
scalar value difference from that datum is an input to the aggregation.
Codex AI; attributed actual Mathlib calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

theorem exists_smooth_compact_projected_quadratic_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ K : ℝ≥0,0<K ∧ ∀ (P : E →L[ℝ] E) (x y : E),
      ‖f (P y)-f (P x)-((fderiv ℝ f (P x)).comp P) (y-x)‖
        ≤(K : ℝ)*‖P‖^2*‖y-x‖^2 := by
  obtain ⟨K,hK,hTaylor⟩ := exists_smooth_compact_global_quadratic_remainder f hf hfc
  refine ⟨K,hK,?_⟩
  intro P x y
  have hb : ‖P y-P x‖^2≤‖P‖^2*‖y-x‖^2 := by
    rw [←map_sub]
    have hh := pow_le_pow_left₀ (norm_nonneg (P (y-x))) (P.le_opNorm (y-x)) 2
    simpa only [mul_pow] using hh
  calc
    _ = ‖f (P y)-f (P x)-fderiv ℝ f (P x) (P y-P x)‖ := by
      simp only [ContinuousLinearMap.comp_apply,map_sub]
    _ ≤ (K : ℝ)*‖P y-P x‖^2 := hTaylor (P x) (P y)
    _ ≤ (K : ℝ)*(‖P‖^2*‖y-x‖^2) := mul_le_mul_of_nonneg_left hb K.coe_nonneg
    _ = _ := by ring

theorem exists_smooth_compact_projected_affine_value_budget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ K : ℝ≥0,0<K ∧
      ∀ (P : E →L[ℝ] E) (u : E → ℝ) (x : E) (r Evalue : ℝ),0≤r →
      (∀ y∈ball x r,‖u y-f (P y)‖≤Evalue) →
      ∀ y∈ball x r,
        ‖u y-f (P x)-((fderiv ℝ f (P x)).comp P) (y-x)‖
          ≤Evalue+(K : ℝ)*‖P‖^2*r^2 := by
  obtain ⟨K,hK,hTaylor⟩ := exists_smooth_compact_projected_quadratic_remainder f hf hfc
  refine ⟨K,hK,?_⟩
  intro P u x r Evalue hr hValue y hy
  have hd : ‖y-x‖≤r := by simpa only [dist_eq_norm] using (mem_ball.mp hy).le
  have hs : ‖y-x‖^2≤r^2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hEq : u y-f (P x)-((fderiv ℝ f (P x)).comp P) (y-x)=
      (u y-f (P y))+
        (f (P y)-f (P x)-((fderiv ℝ f (P x)).comp P) (y-x)) := by ring
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add (hValue y hy)
    ((hTaylor P x y).trans (mul_le_mul_of_nonneg_left hs (by positivity))))

theorem exists_uniform_own_projected_affine_value_tolerance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (P : E →L[ℝ] E) (A η : ℝ) (hA : 0<A) (hη : 0<η) :
    ∃ δ Cscale : ℝ,0<δ ∧ δ<1 ∧ 0<Cscale ∧
      ∀ (u : E → ℝ) (x : E) (r amp : ℝ),0<r → 0<amp → r≤amp/Cscale →
      (∀ y∈ball x r,‖u y-f (P y)‖≤δ*amp*A*r) →
      ∀ y∈ball x r,
        ‖u y-f (P x)-((fderiv ℝ f (P x)).comp P) (y-x)‖≤η*amp*r := by
  obtain ⟨K,hK,hBudget⟩ := exists_smooth_compact_projected_affine_value_budget f hf hfc
  let D : ℝ := (K : ℝ)*‖P‖^2+1
  let δ : ℝ := min (η/(4*A)) (1/2)
  let Cscale : ℝ := 4*D/η
  have hD : 0<D := by dsimp only [D];positivity
  have hδ : 0<δ := lt_min (div_pos hη (by positivity)) (by norm_num)
  have hδ1 : δ<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hCscale : 0<Cscale := div_pos (by positivity) hη
  have hδA : δ*A≤η/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*A)).mp (min_le_left (η/(4*A)) (1/2))
    nlinarith only [hh]
  have hCe : Cscale*η=4*D := by dsimp only [Cscale];field_simp
  have hKD : (K : ℝ)*‖P‖^2≤D := by dsimp only [D];linarith
  refine ⟨δ,Cscale,hδ,hδ1,hCscale,?_⟩
  intro u x r amp hr hamp hRadius hValue y hy
  have hRad := mul_le_mul_of_nonneg_right ((le_div_iff₀ hCscale).mp hRadius) hη.le
  rw [mul_assoc,hCe] at hRad
  have hRadR := mul_le_mul_of_nonneg_right hRad hr.le
  have hQuad : (K : ℝ)*‖P‖^2*r^2≤(η/4)*amp*r := by
    have hh := mul_le_mul_of_nonneg_right hKD (sq_nonneg r)
    nlinarith only [hRadR,hh]
  have hLin : δ*amp*A*r≤(η/4)*amp*r := by
    have hh := mul_le_mul_of_nonneg_right hδA (mul_nonneg hamp.le hr.le)
    nlinarith only [hh]
  have hb := hBudget P u x r (δ*amp*A*r) hr.le hValue y hy
  nlinarith only [hb,hQuad,hLin,mul_nonneg hη.le (mul_nonneg hamp.le hr.le)]

end WeightedCalderon.CriticalRegularity
