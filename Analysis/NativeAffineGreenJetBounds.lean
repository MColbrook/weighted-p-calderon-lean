module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Tactic

/-! Actual all-order inverse-affine derivative bounds from a genuine smooth
germ. The derivatives are those of the ORIGINAL function at the original
point. No affine-jet or locality certificate is assumed. Mathlib translation,
scalar-composition, norm and genuine derivative-germ theorems (Apache-2.0)
are reused. New AI proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem native_iteratedFDeriv_inverse_affine
    (H : E → ℝ) (hH : ContDiff ℝ ∞ H) (p : E) (s : ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => H (s⁻¹ • (z-p))) p =
      (s⁻¹)^k • iteratedFDeriv ℝ k H 0 := by
  let K : E → ℝ := fun z => H (s⁻¹ • z)
  have hHk : ContDiff ℝ k H := hH.of_le (by simp)
  have htr := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := K) k p p
  have hsc := congrFun (iteratedFDeriv_comp_const_smul (s⁻¹) hHk) (0 : E)
  exact htr.trans (by simpa only [sub_self,smul_zero] using hsc)

theorem native_iteratedFDeriv_bound_of_affine_germ
    (f H : E → ℝ) (hH : ContDiff ℝ ∞ H)
    (p : E) (s : ℝ) (hs : 0<s)
    (he : H =ᶠ[𝓝 (0 : E)] fun z => f (p+s • z))
    (m : ℕ) (C : ℝ) (hC : 0≤C)
    (hBound : ∀ k≤m,‖iteratedFDeriv ℝ k H 0‖≤C) :
    ∀ k≤m,‖iteratedFDeriv ℝ k f p‖ ≤ (max 1 |s⁻¹|)^m*C := by
  have hc : Continuous (fun z : E => s⁻¹ • (z-p)) :=
    (continuous_id.sub continuous_const).const_smul _
  have ht : Tendsto (fun z : E => s⁻¹ • (z-p)) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self,smul_zero] using hc.continuousAt.tendsto (x := p)
  have heP : (fun z : E => H (s⁻¹ • (z-p))) =ᶠ[𝓝 p] f := by
    filter_upwards [he.comp_tendsto ht] with z hz
    exact hz.trans (congrArg f (by rw [smul_inv_smul₀ hs.ne']; abel))
  intro k hk
  have hder : iteratedFDeriv ℝ k f p =
      (s⁻¹)^k • iteratedFDeriv ℝ k H 0 :=
    ((heP.iteratedFDeriv ℝ k).eq_of_nhds).symm.trans
      (native_iteratedFDeriv_inverse_affine H hH p s k)
  have hpow : |s⁻¹|^k ≤ (max 1 |s⁻¹|)^m :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) k).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
  rw [hder,norm_smul,Real.norm_eq_abs,abs_pow]
  exact mul_le_mul hpow (hBound k hk) (norm_nonneg _) (by positivity)

end WeightedCalderon.DistributionRegularity
