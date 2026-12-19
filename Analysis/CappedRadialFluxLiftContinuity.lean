module
public import CappedRadialFluxLift
public import CappedNormalizedMatrix

/-! Continuity and actual normalized Jacobian action of the canonical radial lift.
The same explicit vector is used in the constitutive identity and in the native
load construction. No derivative bound of b enters these pointwise facts.
Reuse: Mathlib continuity, pinned PDEAtlas finite Jacobian action and the proved
capped radial identity; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open PDE.Analysis
open scoped InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem continuous_cappedRadialFluxLift
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) :
    Continuous (fun x : E × ℝ => cappedRadialFluxLift p ε L x.2 x.1) := by
  have hNs : Continuous (fun x : E × ℝ => ‖x.1‖^2) := continuous_fst.norm.pow 2
  have hB : Continuous (fun x : E × ℝ => cappedGradientBase ε L x.1) :=
    continuous_const.add ((continuous_const.mul hNs).div (continuous_const.add hNs)
      (fun x => (add_pos_of_pos_of_nonneg hL (sq_nonneg ‖x.1‖)).ne'))
  have hFrac : Continuous (fun x : E × ℝ => cappedRadialFraction ε L x.1) :=
    (continuous_const.mul hNs).div (((continuous_const.add hNs).pow 2).mul hB)
      (fun x => (mul_pos (sq_pos_of_pos
        (add_pos_of_pos_of_nonneg hL (sq_nonneg ‖x.1‖)))
          (cappedGradientBase_pos ε L hε hL x.1)).ne')
  have hDen : Continuous (fun x : E × ℝ =>
      1+(p-2)*cappedRadialFraction ε L x.1) :=
    continuous_const.add (continuous_const.mul hFrac)
  have hDenPos (x : E × ℝ) : 0 < 1+(p-2)*cappedRadialFraction ε L x.1 := by
    obtain ⟨h0,h1⟩ := cappedRadialFraction_bounds ε L hε hL x.1
    have hh := scalar_quadratic_bounds p 1 (cappedRadialFraction ε L x.1)
      zero_le_one h0 h1
    have hmin : 0 < min 1 (p-1) := lt_min zero_lt_one (by linarith)
    exact hmin.trans_le (by simpa only [mul_one] using hh.1)
  exact (continuous_snd.div hDen (fun x => (hDenPos x).ne')).smul continuous_fst

theorem actual_normalized_capped_jacobian_radial_lift {n : ℕ}
    (p μ ε L d : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j : Fin n,jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a i j*
      (cappedRadialFluxLift p ε L d a) j) =
      d*((((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L a) i) := by
  have hFactor :
      (∑ j : Fin n,jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a i j*
        (cappedRadialFluxLift p ε L d a) j) =
      (((ε+μ^2)^((p-2)/2))⁻¹)*
        ∑ j : Fin n,jacobianMatrix (cappedRegularizedFlux p 1 ε L) a i j*
          (cappedRadialFluxLift p ε L d a) j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [jacobianMatrix_cappedScaleNormalizedFlux p μ ε L hε hL]
    ring
  rw [hFactor]
  have hd := hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL a
  have hh := PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul
    hd.differentiableAt (cappedRadialFluxLift p ε L d a) i
  rw [hh,hd.fderiv,(cappedRadialFluxLift_identity_and_bound p ε L d hp hε hL a).1]
  change (((ε+μ^2)^((p-2)/2))⁻¹)*(d*(cappedRegularizedFlux p 1 ε L a) i) =
    d*((((ε+μ^2)^((p-2)/2))⁻¹)*(cappedRegularizedFlux p 1 ε L a) i)
  ring

end WeightedCalderon.CriticalRegularity
