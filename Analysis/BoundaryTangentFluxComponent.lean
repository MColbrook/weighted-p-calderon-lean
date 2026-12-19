module

public import CappedNormalProjectionPrimitive
public import BoundaryNormalProjectionError
public import CappedRelativeFluxSmallness

/-! True tangent component of the nearby physical capped flux.
The center-tangent covector is paired with the ACTUAL orthogonal projection
of the flux; the nearby-cotangent error is retained separately. True
datum/difference budgets construct the projected-state smallness, and the
all-p flux growth gives a cap-uniform delta^min(1,p-1)*sigma*mu component
bound. No projected component or hidden normal alignment is supplied.
The displayed center orthogonality is proved for genuine aligned charts
by BoundaryNormalAlignedChart; finite source realization is separate.
Codex AI; reuse pinned Hilbert projection/CLM calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

theorem inner_boundaryNormalProjection_eq_of_tangent
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (v u z : F) (hu : ⟪u,v⟫_ℝ=0) :
    ⟪u,boundaryNormalProjection v z⟫_ℝ=⟪u,z⟫_ℝ := by
  let K := (ℝ ∙ v)ᗮ
  have hm : u∈K := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu
  have hp : K.starProjection u=u := Submodule.starProjection_eq_self_iff.mpr hm
  change ⟪u,K.starProjection z⟫_ℝ=_
  rw [←Submodule.inner_starProjection_left_eq_right K,hp]

theorem nearby_tangent_flux_component_abs_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M M0 : E→L[ℝ]F) (u w : E) (z : F)
    (horth : ⟪M0 u,M0 w⟫_ℝ=0) :
    |⟪M u,z⟫_ℝ|≤
      ‖M0 u‖*‖boundaryNormalProjection (M0 w) z‖+
        (‖M-M0‖*‖u‖)*‖z‖ := by
  have heq : M u=M0 u+(M-M0) u := by
    simp only [ContinuousLinearMap.sub_apply]
    abel
  rw [heq,inner_add_left]
  have hp := inner_boundaryNormalProjection_eq_of_tangent (M0 w) (M0 u) z horth
  calc
    _≤|⟪M0 u,z⟫_ℝ|+|⟪(M-M0) u,z⟫_ℝ| := abs_add_le _ _
    _=|⟪M0 u,boundaryNormalProjection (M0 w) z⟫_ℝ|+
        |⟪(M-M0) u,z⟫_ℝ| := by rw [hp]
    _≤‖M0 u‖*‖boundaryNormalProjection (M0 w) z‖+
        ‖(M-M0) u‖*‖z‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _≤_ := by
      have hh := mul_le_mul_of_nonneg_right ((M-M0).le_opNorm u) (norm_nonneg z)
      linarith only [hh]

theorem exists_uniform_nearby_tangent_capped_flux_component_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (p B Cg D : ℝ) (hp : 1<p) (hCg : 0<Cg) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 →
      ∀ (M M0 : E→L[ℝ]F) (r u w : E) (s : ℝ),
      ‖u‖≤1 → ‖w‖≤1 → ‖M‖≤Cg → ‖M0‖≤Cg →
      ⟪M0 u,M0 w⟫_ℝ=0 →
      |s|≤D*μ → ‖r‖≤δ*μ/(2*Cg) → ‖M-M0‖≤δ/(2*D) →
      ‖M (r+s • w)‖≤μ →
        |⟪M u,cappedRegularizedFlux p 1 ε L (M (r+s • w))⟫_ℝ|≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ := by
  obtain ⟨Cp,hCp,hProject⟩ := exists_uniform_capped_projected_flux_smallness (E := F) p B hp
  obtain ⟨Cf,hCf,hFlux⟩ := exists_uniform_capped_flux_small_amplitude_bound (E := F) p B hp
  let C := Cg*Cp+Cf/(2*D)+1
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 M M0 r u w s hu hw hM hM0 horth hs hr hdiff hq
  let q := M (r+s • w)
  let σ := (ε+μ^2)^((p-2)/2)
  let β := min (1 : ℝ) (p-1)
  have hσ : 0<σ := Real.rpow_pos_of_pos (by positivity) _
  have hβ : 0≤δ^β := Real.rpow_nonneg hδ _
  have hδβ : δ≤δ^β := Real.self_le_rpow_of_le_one hδ hδ1 (min_le_left _ _)
  have hdw : ‖M-M0‖*‖w‖≤δ/(2*D) :=
    ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq (mul_one _)).trans hdiff
  have hpq := boundaryNormalProjection_cotangent_band_of_explicit_bounds
    M M0 r w s Cg D μ δ hCg hD hμ.le hδ hM hr hs hdw
  have hJp := hProject μ ε L δ hμ hμB hε hL hδ hδ1
    (boundaryNormalProjection (M0 w)) (boundaryNormalProjection_norm_le _) q hq hpq
  have hJ : ‖cappedRegularizedFlux p 1 ε L q‖≤Cf*σ*μ := by
    simpa only [Real.one_rpow,one_mul,mul_one,σ] using!
      hFlux μ ε L 1 hμ hμB hε hL (by norm_num) le_rfl q (by simpa only [one_mul] using hq)
  have hu0 : ‖M0 u‖≤Cg :=
    (M0.le_opNorm u).trans ((mul_le_mul hM0 hu (norm_nonneg _) hCg.le).trans_eq (mul_one _))
  have hdu : ‖M-M0‖*‖u‖≤δ/(2*D) :=
    ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (mul_one _)).trans hdiff
  have hbase := nearby_tangent_flux_component_abs_bound M M0 u w
    (cappedRegularizedFlux p 1 ε L q) horth
  have h1 := mul_le_mul hu0 hJp (norm_nonneg _) hCg.le
  have h2 := mul_le_mul hdu hJ (norm_nonneg _)
    (div_nonneg hδ (by positivity : 0≤2*D))
  have h3 := mul_le_mul_of_nonneg_right hδβ
    (by positivity : 0≤(Cf/(2*D))*σ*μ)
  have heq : (δ/(2*D))*(Cf*σ*μ)=(Cf/(2*D))*σ*μ*δ := by ring
  rw [heq] at h2
  dsimp only [C]
  nlinarith only [hbase,h1,h2,h3,mul_nonneg hβ (mul_nonneg hσ.le hμ.le)]

end WeightedCalderon.CriticalRegularity
