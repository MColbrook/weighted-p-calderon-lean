module

public import BoundaryReferenceAnnulus
public import CappedProjectedStripPrimitive
public import CappedRelativeLevelEllipticity

/-! A genuine positive physical reference annulus and its uniform tensor.
Explicit center-normal, datum and cotangent-difference budgets give the
lower floor; actual endpoint convexity gives the upper band on the WHOLE
positive scalar interval. The true capped tensor then has uniform normalized
ellipticity and operator norm, with constants before EVERY original cap,
amplitude, line and level. No annulus or tensor certificate is supplied.
Source finite-chart budget realization remains separate.
Codex AI; reuse attributed all-p relative ellipticity.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false

theorem physical_reference_strip_band_of_explicit_budgets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M M0 : E→L[ℝ]F) (r w : E)
    (a c Cg D μ δ lo k : ℝ)
    (ha : 0<a) (hc : 0<c) (hCg : 0<Cg) (hD : 0<D) (hμ : 0<μ)
    (hδ : 0≤δ) (hδsmall : δ≤a*c/2)
    (hnormal : c≤‖M0 w‖) (hM : ‖M‖≤Cg)
    (hr : ‖r‖≤δ*μ/(2*Cg))
    (hdiff : ‖M-M0‖*‖w‖≤δ/(2*D))
    (hlo : a*μ≤lo) (hlok : lo≤k) (hk : k≤D*μ)
    (hqlo : ‖M (r+lo • w)‖≤μ) (hqk : ‖M (r+k • w)‖≤μ) :
    ∀ t∈Set.Icc lo k,(a*c/2)*μ≤‖M (r+t • w)‖ ∧ ‖M (r+t • w)‖≤μ := by
  have hupp := norm_affine_state_line_le_between_endpoints
    (M r) (M w) lo k μ hlok
      (by simpa only [map_add,map_smul] using hqlo)
      (by simpa only [map_add,map_smul] using hqk)
  intro t ht
  constructor
  · exact physical_reference_line_lower_bound_of_explicit_budgets M M0 r w
      a c Cg D μ δ t ha hc hCg hD hμ hδ hδsmall hnormal hM hr hdiff
        (hlo.trans ht.1) (ht.2.trans hk)
  · simpa only [map_add,map_smul] using hupp t ht

theorem exists_uniform_physical_reference_strip_tensor_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (p B a c Cg D : ℝ) (hp : 1<p)
    (ha : 0<a) (hc : 0<c) (hCg : 0<Cg) (hD : 0<D) :
    ∃ α Λ : ℝ,0<α ∧ 0≤Λ ∧
      ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤a*c/2 →
      ∀ (M M0 : E→L[ℝ]F) (r w : E) (lo k : ℝ),
      c≤‖M0 w‖ → ‖M‖≤Cg → ‖r‖≤δ*μ/(2*Cg) →
      ‖M-M0‖*‖w‖≤δ/(2*D) →
      a*μ≤lo → lo≤k → k≤D*μ →
      ‖M (r+lo • w)‖≤μ → ‖M (r+k • w)‖≤μ →
      ∀ t∈Set.Icc lo k,
        ‖((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L (M (r+t • w))‖≤Λ ∧
        ∀ v : F,α*‖v‖^2≤
          ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L
            (M (r+t • w))) v,v⟫_ℝ := by
  let θ := min (1 : ℝ) (a*c/2)
  have hθ : 0<θ := lt_min zero_lt_one (by positivity)
  have hθ1 : θ≤1 := min_le_left _ _
  obtain ⟨α,Λ,hα,hΛ,hbound⟩ :=
    exists_uniform_normalized_capped_tensor_relative_level_bounds (E := F)
      p θ B hp hθ hθ1
  refine ⟨α,Λ,hα,hΛ,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδsmall M M0 r w lo k
    hnormal hM hr hdiff hlo hlok hk hqlo hqk t ht
  have hband := physical_reference_strip_band_of_explicit_budgets M M0 r w
    a c Cg D μ δ lo k ha hc hCg hD hμ hδ hδsmall hnormal hM hr hdiff
      hlo hlok hk hqlo hqk t ht
  apply hbound μ ε L hμ hμB hε hL (M (r+t • w)) _ hband.2
  exact (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (a*c/2)) hμ.le).trans hband.1

end WeightedCalderon.CriticalRegularity
