module

public import CappedNormalProjectionPrimitive
public import Mathlib.Analysis.Normed.Module.Convex

/-! A true affine state-line upper band follows from its ACTUAL endpoints.
Convexity of the closed norm ball is pulled back by the genuine affine map;
no interval-band certificate, sign restriction on s or division by s is
assumed. Together with the constructed normal projection this discharges
the entire attained line/projection band in the projected primitive bound.
Actual chart/datum matching and boundary oscillation remain separate.
Reuse pinned affine/convex calculus and attributed constitutive estimates.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

theorem norm_affine_state_line_le_of_endpoint_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) (s μ : ℝ) (ha : ‖a‖≤μ) (hb : ‖a+s • v‖≤μ) :
    ∀ t∈Set.uIcc (0 : ℝ) s,‖a+t • v‖≤μ := by
  let F : ℝ→ᵃ[ℝ]E := AffineMap.lineMap a (a+v)
  have hF (t : ℝ) : F t=a+t • v := by
    dsimp only [F]
    rw [AffineMap.lineMap_apply_module]
    module
  have hc : Convex ℝ (F ⁻¹' Metric.closedBall (0 : E) μ) :=
    (convex_closedBall (0 : E) μ).affine_preimage F
  have h0 : (0 : ℝ)∈F ⁻¹' Metric.closedBall (0 : E) μ := by
    simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right,hF,zero_smul,add_zero] using ha
  have hs : s∈F ⁻¹' Metric.closedBall (0 : E) μ := by
    simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right,hF] using hb
  intro t ht
  have hseg : t∈segment ℝ (0 : ℝ) s := by
    rwa [segment_eq_uIcc]
  have hh := hc.segment_subset h0 hs hseg
  have hh' : ‖F t‖≤μ := by
    simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using hh
  rw [hF] at hh'
  exact hh'

theorem exists_uniform_capped_normal_projected_primitive_endpoint_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p B D : ℝ) (hp : 1<p) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ a v : E,∀ s : ℝ,
      |s|≤D*μ → ‖a‖≤δ*μ → ‖a+s • v‖≤μ →
        ‖∫ t in (0 : ℝ)..s,
          boundaryNormalProjection v (cappedRegularizedFlux p 1 ε L (a+t • v))‖≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ^2 := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_uniform_capped_normal_projected_primitive_bound (E := E) p B D hp hD
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 a v s hs ha hb
  apply hbound μ ε L δ hμ hμB hε hL hδ hδ1 a v s hs ha
  apply norm_affine_state_line_le_of_endpoint_bounds a v s μ
  · exact ha.trans ((mul_le_mul_of_nonneg_right hδ1 hμ.le).trans_eq (one_mul μ))
  · exact hb

end WeightedCalderon.CriticalRegularity
