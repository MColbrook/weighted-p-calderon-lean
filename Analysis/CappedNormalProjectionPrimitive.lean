module

public import CappedProjectedPrimitiveSmallness
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Actual Hilbert projection eliminates the normal state from the projected
reference line. The contractive projection is CONSTRUCTED onto the genuine
orthogonal complement of the normal line, with no projection certificate.
The all-p primitive bound then follows from a true small tangential datum,
actual upper/length bands and pinned orthogonal-projection calculus.
No arbitrary chart row is assumed orthogonal: matching this actual physical
projection to a boundary chart is still a separate geometry obligation.
Reuse Mathlib Projection.Basic and attributed capped primitive estimates.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

def boundaryNormalProjection {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : E) : E→L[ℝ]E :=
  (ℝ ∙ v)ᗮ.starProjection

theorem boundaryNormalProjection_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : E) : ‖boundaryNormalProjection v‖≤1 :=
  (ℝ ∙ v)ᗮ.starProjection_norm_le

theorem boundaryNormalProjection_normal_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : E) : boundaryNormalProjection v v=0 :=
  Submodule.starProjection_orthogonalComplement_singleton_eq_zero v

theorem boundaryNormalProjection_affine_line {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a v : E) (t : ℝ) :
    boundaryNormalProjection v (a+t • v)=boundaryNormalProjection v a := by
  rw [map_add,map_smul,boundaryNormalProjection_normal_eq_zero,smul_zero,add_zero]

theorem exists_uniform_capped_normal_projected_primitive_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p B D : ℝ) (hp : 1<p) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 → ∀ a v : E,∀ s : ℝ,
      |s|≤D*μ → ‖a‖≤δ*μ →
      (∀ t∈Set.uIcc (0 : ℝ) s,‖a+t • v‖≤μ) →
        ‖∫ t in (0 : ℝ)..s,
          boundaryNormalProjection v (cappedRegularizedFlux p 1 ε L (a+t • v))‖≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ^2 := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_uniform_capped_projected_state_primitive_quadratic_bound (E := E) p B D hp hD
  refine ⟨C,hC,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 a v s hs ha hstate
  apply hbound μ ε L δ hμ hμB hε hL hδ hδ1
    (boundaryNormalProjection v) (boundaryNormalProjection_norm_le v) a v s hs hstate
  intro t ht
  rw [boundaryNormalProjection_affine_line]
  exact ((ℝ ∙ v)ᗮ.norm_starProjection_apply_le a).trans ha

end WeightedCalderon.CriticalRegularity
