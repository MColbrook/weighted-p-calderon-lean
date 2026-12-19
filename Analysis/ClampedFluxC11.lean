module

public import ExactMonotoneFluxExtension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! True global derivative Lipschitz bounds for the exact monotone flux.
In finite dimension the actual modification is linear outside a fixed
ball. Subtracting that actual linear map gives a genuinely compact smooth
map; its actual Frechet derivative is compact and smooth, so Mathlib's
proved global compact-smooth Lipschitz theorem applies. This supplies the
real C1,1 hypothesis needed after subtracting smooth Dirichlet data, not a
regularity certificate for an unknown PDE solution.
Author: Codex AI. Reuse: Mathlib compact-smooth
Lipschitz/fderiv support theorems (Apache-2.0), and the preceding proved
radial extension with its genuine constant logarithmic tails. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem exists_lipschitz_fderiv_of_linear_at_infinity [FiniteDimensional ℝ E]
    (F : E → E) (hF : ContDiff ℝ ∞ F) (L : E →L[ℝ] E) (R : ℝ)
    (hOut : ∀ z,R≤‖z‖ → F z=L z) :
    ∃ K : NNReal,LipschitzWith K (fderiv ℝ F) := by
  let G : E → E := fun z ↦ F z-L z
  have hG : ContDiff ℝ ∞ G := hF.sub L.contDiff
  have hs : Function.support G⊆closedBall (0 : E) R := by
    intro z hz
    by_contra hn
    have hr : R<‖z‖ := lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hn)
    exact hz (sub_eq_zero.mpr (hOut z hr.le))
  have hGc : HasCompactSupport G :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport G)
      (closure_minimal hs isClosed_closedBall)
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hGc.fderiv ℝ) hDG (by simp)
  have hd (z : E) : fderiv ℝ G z=fderiv ℝ F z-L := by
    change fderiv ℝ (F-(L : E → E)) z=fderiv ℝ F z-L
    rw [fderiv_sub (hF.differentiable (by simp) z) L.differentiableAt,L.fderiv]
  refine ⟨K,lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_⟩
  have he : fderiv ℝ F x-fderiv ℝ F y=fderiv ℝ G x-fderiv ℝ G y := by
    rw [hd,hd]
    abel
  rw [he]
  exact hK.norm_sub_le x y

 theorem clampedRadialFlux_linear_outside (p : ℝ) (ell : ℝ → ℝ) (A B : ℝ)
    (hright : ∀ t,B≤t → ell t=ell B) (z : E)
    (hz : max 1 (Real.exp B)≤‖z‖) :
    clampedRadialFlux p ell A z=Real.exp (((p-2)/2)*ell B) • z := by
  have h1 : 1≤‖z‖ := (le_max_left 1 (Real.exp B)).trans hz
  have he : Real.exp B≤‖z‖ := (le_max_right 1 (Real.exp B)).trans hz
  have hn : z≠0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le h1))
  have hs : Real.exp B≤‖z‖^2 := by nlinarith only [h1,he]
  have hlog : B≤Real.log (‖z‖^2) :=
    (Real.le_log_iff_exp_le (sq_pos_of_pos (norm_pos_iff.mpr hn))).mpr hs
  simp only [clampedRadialFlux,clampedRadialWeight,clampedLogNormSq,ite_eq_right hn,hright _ hlog]

 theorem exists_lipschitz_fderiv_clampedRadialFlux [FiniteDimensional ℝ E]
    (p : ℝ) (ell : ℝ → ℝ) (hell : ContDiff ℝ ∞ ell) (A B : ℝ)
    (hleft : ∀ t,t≤A → ell t=ell A) (hright : ∀ t,B≤t → ell t=ell B) :
    ∃ K : NNReal,LipschitzWith K (fderiv ℝ (clampedRadialFlux (E := E) p ell A)) := by
  let L : E →L[ℝ] E := Real.exp (((p-2)/2)*ell B) • ContinuousLinearMap.id ℝ E
  exact exists_lipschitz_fderiv_of_linear_at_infinity (clampedRadialFlux p ell A)
    (clampedRadialFlux_contDiff p ell hell A hleft) L (max 1 (Real.exp B))
    (clampedRadialFlux_linear_outside p ell A B hright)

end WeightedCalderon.Extension
