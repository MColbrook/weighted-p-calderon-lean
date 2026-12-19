module

public import CappedNormalProjectionPrimitive

/-! Actual nearby-cotangent projection error with a fixed center projection.
The normal covector at the center is annihilated by the CONSTRUCTED
orthogonal projection. Exact linear algebra isolates the datum term and
the genuine difference M-M0; norm and explicit positive geometry budgets
give the attained projected band. No arbitrary chart alignment, Lipschitz
modulus, PDE energy or desired projected estimate is assumed.
Actual C2 chart budgets must instantiate these displayed coefficient
differences in the source specialization.
Reuse pinned real Hilbert projection and operator norms.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem boundaryNormalProjection_cotangent_split
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M M0 : F→L[ℝ]E) (r w : F) (s : ℝ) :
    boundaryNormalProjection (M0 w) (M (r+s • w))=
      boundaryNormalProjection (M0 w) (M r)+
        s • boundaryNormalProjection (M0 w) ((M-M0) w) := by
  have hh : boundaryNormalProjection (M0 w) (M w)=
      boundaryNormalProjection (M0 w) ((M-M0) w) := by
    rw [ContinuousLinearMap.sub_apply,map_sub,
      boundaryNormalProjection_normal_eq_zero,sub_zero]
  simp only [map_add,map_smul,hh]

theorem boundaryNormalProjection_cotangent_norm_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M M0 : F→L[ℝ]E) (r w : F) (s : ℝ) :
    ‖boundaryNormalProjection (M0 w) (M (r+s • w))‖≤
      ‖M‖*‖r‖+|s| *‖M-M0‖*‖w‖ := by
  have hc (z : E) : ‖boundaryNormalProjection (M0 w) z‖≤‖z‖ :=
    (ℝ ∙ M0 w)ᗮ.norm_starProjection_apply_le z
  rw [boundaryNormalProjection_cotangent_split]
  calc
    _≤‖boundaryNormalProjection (M0 w) (M r)‖+
      ‖s • boundaryNormalProjection (M0 w) ((M-M0) w)‖ := norm_add_le _ _
    _=‖boundaryNormalProjection (M0 w) (M r)‖+
      |s| *‖boundaryNormalProjection (M0 w) ((M-M0) w)‖ := by
      rw [norm_smul,Real.norm_eq_abs]
    _≤‖M‖*‖r‖+|s| *(‖M-M0‖*‖w‖) :=
      add_le_add ((hc _).trans (M.le_opNorm r))
        (mul_le_mul_of_nonneg_left ((hc _).trans ((M-M0).le_opNorm w)) (abs_nonneg _))
    _=‖M‖*‖r‖+|s| *‖M-M0‖*‖w‖ := by ring

theorem boundaryNormalProjection_cotangent_band_of_explicit_bounds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M M0 : F→L[ℝ]E) (r w : F) (s C D μ δ : ℝ)
    (hC : 0<C) (hD : 0<D) (hμ : 0≤μ) (hδ : 0≤δ)
    (hM : ‖M‖≤C) (hr : ‖r‖≤δ*μ/(2*C)) (hs : |s|≤D*μ)
    (hdiff : ‖M-M0‖*‖w‖≤δ/(2*D)) :
    ‖boundaryNormalProjection (M0 w) (M (r+s • w))‖≤δ*μ := by
  have ha : C*(δ*μ/(2*C))=δ*μ/2 := by field_simp [hC.ne']
  have hb : (D*μ)*(δ/(2*D))=δ*μ/2 := by field_simp [hD.ne']
  have h1 : ‖M‖*‖r‖≤δ*μ/2 :=
    (mul_le_mul hM hr (norm_nonneg _) hC.le).trans_eq ha
  have h2 : |s| *(‖M-M0‖*‖w‖)≤δ*μ/2 :=
    (mul_le_mul hs hdiff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg hD.le hμ)).trans_eq hb
  have hh := boundaryNormalProjection_cotangent_norm_bound M M0 r w s
  nlinarith only [hh,h1,h2]

end WeightedCalderon.CriticalRegularity
