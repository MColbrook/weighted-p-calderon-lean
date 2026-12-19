module

public import GenericNativeCoefficients

/-! True continuous positive-definite matrices have DERIVED uniform elliptic
constants on every compact set, in every finite Euclidean dimension. The lower
bound is the actual compact minimum on the unit sphere; the upper bound is the
actual compact maximum on a pair of unit spheres. Empty compact
sets and zero-dimensional spaces need no omitted branch. No band certificate.
AI-author Codex AI; Mathlib compact extrema, matrix positive
quadratic forms and TauCeti's actual continuous bilinear matrix map are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal Sobolev ContDiff Distributions Matrix.Norms.Elementwise
open SobolevSpace.GraphSpace Matrix
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_uniformlyEllipticOn_of_compact_posDef
    (K : Set E) (hK : IsCompact K)
    (a : E → Matrix (Fin n) (Fin n) ℝ) (ha : ContinuousOn a K)
    (hpos : ∀ x ∈ K, (a x).PosDef) :
    ∃ lo hi : ℝ, TauCeti.PDE.UniformlyEllipticOn K a lo hi := by
  let B := fun x => TauCeti.PDE.matrixBilinearForm (a x)
  have hB : ContinuousOn B K :=
    TauCeti.PDE.continuous_matrixBilinearForm.comp_continuousOn ha
  have hprod : ContinuousOn (fun z : E × E => B z.1 z.2 z.2)
      (K ×ˢ Metric.sphere (0 : E) 1) :=
    ((hB.comp continuous_fst.continuousOn (fun _ hz => hz.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hpositive : ∀ z ∈ K ×ˢ Metric.sphere (0 : E) 1,
      0 < B z.1 z.2 z.2 := by
    intro z hz
    have hn : ‖z.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
    have hne : (z.2 : Fin n → ℝ) ≠ 0 := by
      intro hzero
      have he : z.2 = 0 := by ext i; exact congrFun hzero i
      simp only [he,norm_zero] at hn
      norm_num at hn
    change 0 < TauCeti.PDE.matrixBilinearForm (a z.1) z.2 z.2
    rw [TauCeti.PDE.matrixBilinearForm_self]
    exact (hpos z.1 hz.1).toQuadraticForm' _ hne
  obtain ⟨lo,hlo,hmin⟩ :=
    (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' hprod hpositive
  have hp2 : ContinuousOn (fun z : E × E × E => |B z.1 z.2.1 z.2.2|)
      (K ×ˢ Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) :=
    (((hB.comp continuous_fst.continuousOn (fun _ hz => hz.1)).clm_apply
      continuous_snd.fst.continuousOn).clm_apply
      continuous_snd.snd.continuousOn).abs
  obtain ⟨C,hC⟩ := ((hK.prod ((isCompact_sphere (0 : E) 1).prod
    (isCompact_sphere (0 : E) 1))).image_of_continuousOn hp2).bddAbove
  let hi := max lo (max C 0)
  refine ⟨lo,hi,hlo,le_max_left _ _,?_⟩
  intro x hx
  refine ⟨?_,?_⟩
  · intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ]
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hn0 : ‖ξ‖ ≠ 0 := ne_of_gt hn
    let v : E := ‖ξ‖⁻¹ • ξ
    have hv : v ∈ Metric.sphere (0 : E) 1 := by
      simp only [Metric.mem_sphere,dist_zero_right,v,norm_smul,Real.norm_eq_abs,
        abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn0]
    have hm := hmin (x,v) ⟨hx,hv⟩
    calc
      lo*‖ξ‖^2 ≤ B x v v*‖ξ‖^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = B x ξ ξ := by
        simp only [v,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
        field_simp
      _ = (a x).toQuadraticForm' ξ := TauCeti.PDE.matrixBilinearForm_self _ _
  · intro η ξ
    by_cases hη : η = 0
    · simp [hη]
    by_cases hξ : ξ = 0
    · simp [hξ]
    have hηn : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hη0 : ‖η‖ ≠ 0 := ne_of_gt hηn
    have hξ0 : ‖ξ‖ ≠ 0 := ne_of_gt hξn
    let v : E := ‖η‖⁻¹ • η
    let w : E := ‖ξ‖⁻¹ • ξ
    have hv : v ∈ Metric.sphere (0 : E) 1 := by
      simp only [Metric.mem_sphere,dist_zero_right,v,norm_smul,Real.norm_eq_abs,
        abs_inv,abs_of_pos hηn,inv_mul_cancel₀ hη0]
    have hw : w ∈ Metric.sphere (0 : E) 1 := by
      simp only [Metric.mem_sphere,dist_zero_right,w,norm_smul,Real.norm_eq_abs,
        abs_inv,abs_of_pos hξn,inv_mul_cancel₀ hξ0]
    have hbound : |B x v w| ≤ C := hC ⟨(x,v,w),⟨hx,hv,hw⟩,rfl⟩
    calc
      |η ⬝ᵥ (a x *ᵥ ξ)| = |B x η ξ| := by
        rw [TauCeti.PDE.matrixBilinearForm_apply]
      _ = |B x v w| *‖η‖*‖ξ‖ := by
        simp only [v,w,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
          abs_mul,abs_inv,abs_of_pos hηn,abs_of_pos hξn]
        field_simp
      _ ≤ C*‖η‖*‖ξ‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)) (norm_nonneg _)
      _ ≤ hi*‖η‖*‖ξ‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (le_max_right lo _))
          (norm_nonneg _)) (norm_nonneg _)

end WeightedCalderon.DistributionRegularity
end
