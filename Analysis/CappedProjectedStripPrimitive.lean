module

public import CappedProjectedPrimitiveEndpoints

/-! True projected primitive differences retain the LOWER-STRIP HEIGHT.
Endpoint convexity discharges every intervening full/projected band.
The cap-uniform projected flux bound is integrated over the actual interval
from k to min(max(N,lo),k), giving delta^beta*sigma*mu times the TRUE
tail height, not a coarse mu-squared error. One constant precedes all
original caps, amplitudes, levels, projections and affine reference lines.
No geometric alignment or boundary trace/PDE estimate is inferred.
Reuse attributed all-p projected flux growth and pinned Bochner calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem norm_affine_state_line_le_between_endpoints
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (r v : E) (a b B : ℝ) (hab : a≤b)
    (ha : ‖r+a • v‖≤B) (hb : ‖r+b • v‖≤B) :
    ∀ t∈Set.Icc a b,‖r+t • v‖≤B := by
  have heq (t : ℝ) : r+a • v+(t-a) • v=r+t • v := by
    simp only [sub_smul]
    abel
  have hs : 0≤b-a := sub_nonneg.mpr hab
  have hline := norm_affine_state_line_le_of_endpoint_bounds (r+a • v) v (b-a) B ha
    (by rw [heq];exact hb)
  intro t ht
  have hm : t-a∈Set.uIcc (0 : ℝ) (b-a) := by
    rw [Set.uIcc_of_le hs]
    exact ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
  have hh := hline (t-a) hm
  simpa only [heq] using hh

theorem exists_uniform_capped_projected_lower_strip_primitive_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p B : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ P : E→L[ℝ]E,‖P‖≤1 → ∀ r v : E,∀ N lo k : ℝ,
      ‖r+min (max N lo) k • v‖≤μ → ‖r+k • v‖≤μ →
      ‖P (r+min (max N lo) k • v)‖≤δ*μ → ‖P (r+k • v)‖≤δ*μ →
        ‖∫ t in k..min (max N lo) k,P (cappedRegularizedFlux p 1 ε L (r+t • v))‖≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ*(k-min (max N lo) k) := by
  obtain ⟨C,hC,hflux⟩ := exists_uniform_capped_projected_flux_smallness (E := E) p B hp
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 P hP r v N lo k ha hb hPa hPb
  let a := min (max N lo) k
  have hak : a≤k := min_le_right _ _
  have hfull := norm_affine_state_line_le_between_endpoints r v a k μ hak ha hb
  have hproject := norm_affine_state_line_le_between_endpoints
    (P r) (P v) a k (δ*μ) hak
      (by simpa only [map_add,map_smul] using hPa)
      (by simpa only [map_add,map_smul] using hPb)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := k) (b := a)
    (C := C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ)
    (f := fun t : ℝ => P (cappedRegularizedFlux p 1 ε L (r+t • v)))
    (fun t ht => by
      have hm : t∈Set.Icc a k := by
        have hm : t∈Set.uIcc k a := ⟨ht.1.le,ht.2⟩
        rwa [Set.uIcc_comm,Set.uIcc_of_le hak] at hm
      apply hflux μ ε L δ hμ hμB hε hL hδ hδ1 P hP (r+t • v) (hfull t hm)
      simpa only [map_add,map_smul] using hproject t hm)
  rw [abs_of_nonpos (sub_nonpos.mpr hak),neg_sub] at hh
  exact hh

end WeightedCalderon.CriticalRegularity
