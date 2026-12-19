module

public import CappedNormalProjectionEndpoints
public import BoundaryNormalProjectionError

/-! Endpoint-only projected primitive estimates for a genuinely nearby
cotangent map. Convexity discharges BOTH full interval-band hypotheses.
The fixed center projection is constructed from the actual normal
covector; its true difference error discharges the projected endpoints.
Only displayed datum/coefficient differences and actual endpoint/length
budgets remain. No uniform chart modulus, alignment or energy estimate is
supplied. Quantitative chart realization is separate from this algebra.
Reuse pinned affine/convex calculus and attributed all-p constitutive bounds.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_capped_projected_primitive_endpoint_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p B D : ℝ) (hp : 1<p) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ P : E→L[ℝ]E,‖P‖≤1 → ∀ a v : E,∀ s : ℝ,
      |s|≤D*μ → ‖a‖≤μ → ‖a+s • v‖≤μ →
      ‖P a‖≤δ*μ → ‖P (a+s • v)‖≤δ*μ →
        ‖∫ t in (0 : ℝ)..s,P (cappedRegularizedFlux p 1 ε L (a+t • v))‖≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ^2 := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_uniform_capped_projected_state_primitive_quadratic_bound (E := E) p B D hp hD
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 P hP a v s hs ha hb hPa hPb
  apply hbound μ ε L δ hμ hμB hε hL hδ hδ1 P hP a v s hs
  · exact norm_affine_state_line_le_of_endpoint_bounds a v s μ ha hb
  · have hh := norm_affine_state_line_le_of_endpoint_bounds
      (P a) (P v) s (δ*μ) hPa (by simpa only [map_add,map_smul] using hPb)
    simpa only [map_add,map_smul] using hh

theorem exists_uniform_nearby_cotangent_projected_primitive_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p B D : ℝ) (hp : 1<p) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ (M M0 : F→L[ℝ]E) (r w : F) (s Cg : ℝ),0<Cg →
      ‖M‖≤Cg → |s|≤D*μ → ‖r‖≤δ*μ/(2*Cg) →
      ‖M-M0‖*‖w‖≤δ/(2*D) → ‖M (r+s • w)‖≤μ →
        ‖∫ t in (0 : ℝ)..s,
          boundaryNormalProjection (M0 w)
            (cappedRegularizedFlux p 1 ε L (M (r+t • w)))‖≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ^2 := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_uniform_capped_projected_primitive_endpoint_bound (E := E) p B D hp hD
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 M M0 r w s Cg hCg hM hs hr hdiff hend
  have heq : Cg*(δ*μ/(2*Cg))=δ*μ/2 := by field_simp [hCg.ne']
  have hMr : ‖M r‖≤δ*μ/2 :=
    (M.le_opNorm r).trans ((mul_le_mul hM hr (norm_nonneg _) hCg.le).trans_eq heq)
  have hδμ : δ*μ≤μ :=
    (mul_le_mul_of_nonneg_right hδ1 hμ.le).trans_eq (one_mul μ)
  have hMrμ : ‖M r‖≤μ := hMr.trans (by nlinarith)
  have hP0 : ‖boundaryNormalProjection (M0 w) (M r)‖≤δ*μ :=
    ((ℝ ∙ M0 w)ᗮ.norm_starProjection_apply_le _).trans (hMr.trans (by nlinarith [mul_nonneg hδ hμ.le]))
  have hP1 := boundaryNormalProjection_cotangent_band_of_explicit_bounds M M0 r w s
    Cg D μ δ hCg hD hμ.le hδ hM hr hs hdiff
  have hh := hbound μ ε L δ hμ hμB hε hL hδ hδ1
    (boundaryNormalProjection (M0 w)) (boundaryNormalProjection_norm_le _) (M r) (M w) s hs
      hMrμ (by simpa only [map_add,map_smul] using hend) hP0
        (by simpa only [map_add,map_smul] using hP1)
  simpa only [map_add,map_smul] using hh

end WeightedCalderon.CriticalRegularity
