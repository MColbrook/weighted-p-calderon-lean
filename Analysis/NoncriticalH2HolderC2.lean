module

public import AnnularSmoothLipschitzFlux
public import SmoothFluxHolderData
public import NativeWeightedFluxLinearization
public import NativeWeakFluxAE
public import NativeFirstFieldSchauder
public import NoncriticalEllipticity
public import GradientMoserExponent

/-!
# Actual noncritical C1,alpha and native H2 give a genuine C2 representative

The actual attained compact gradient band constructs a globally smooth
Lipschitz flux agreeing with the true p-flux and its derivative. Genuine
compactness and the real p-tensor bounds construct all coefficient budgets
and positive ellipticity. Actual original H2 weak differentiation gives
literal divergence forcing, whose Holder bounds are constructed from the
true gradient exponent. Genuine first-field Schauder and weak derivative
uniqueness then give C2. No coefficient/forcing budget, differentiated PDE,
regularity estimate or C2 certificate is supplied.
The original-data specialization supplies its already-proved true H2 and
local C1,alpha graphs; this theorem does not impose a global elliptic
extension hypothesis on the original nonlinear flux.
Author: Codex AI; reused PDEAtlas/Mathlib theorems
and original tensor proofs retain their exact pinned attributions.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open WeightedCalderon.NonlinearRegularity
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem contDiffOn_two_of_actual_noncritical_H2_holder {n : ℕ} [Fact (0 < n)]
    (z : E n) (R : ℝ) (hR : 0 < R) (p : ℝ) (hp : 1 < p)
    (γ v : E n → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγpos : ∀ x ∈ closedBall z R,0 < γ x)
    (hv : ContDiffOn ℝ 1 v (closedBall z R))
    (C β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (hgrad : HolderOnWith C β (gradient v) (closedBall z R))
    (hne : ∀ x ∈ closedBall z R,gradient v x ≠ 0)
    (W : WkpSpaceOn n 2 2 (ball z R))
    (hbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : E n → ℝ)
      =ᵐ[domainMeasure n (ball z R)] v)
    (hzero : HasZeroWeakDivergenceOn (ball z R) (fun i x => flux p (γ x) (gradient v x) i)) :
    ContDiffOn ℝ 2 v (ball z R) := by
  classical
  let Ω := ball z R
  let K := closedBall z R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKne : K.Nonempty := ⟨z,mem_closedBall_self hR.le⟩
  have hg : ContinuousOn (gradient v) K := hgrad.continuousOn hβ
  obtain ⟨xmin,hxmin,hmin⟩ := hK.exists_isMinOn hKne hg.norm
  obtain ⟨xmax,hxmax,hmax⟩ := hK.exists_isMaxOn hKne hg.norm
  obtain ⟨y,hy,hγmin⟩ := hK.exists_isMinOn hKne hγ.continuous.continuousOn
  let c := ‖gradient v xmin‖/2
  let B := ‖gradient v xmax‖+1
  let g0 := γ y
  have hminpos : 0 < ‖gradient v xmin‖ := norm_pos_iff.mpr (hne xmin hxmin)
  have hc : 0 < c := half_pos hminpos
  have hB : 0 < B := by dsimp only [B]; linarith [norm_nonneg (gradient v xmax)]
  have hg0 : 0 < g0 := hγpos y hy
  have hBand (x : E n) (hx : x ∈ K) : c ≤ ‖gradient v x‖ ∧ ‖gradient v x‖ ≤ B := by
    have hl : ‖gradient v xmin‖ ≤ ‖gradient v x‖ := hmin hx
    have hu : ‖gradient v x‖ ≤ ‖gradient v xmax‖ := hmax hx
    dsimp only [c,B]
    constructor <;> linarith
  obtain ⟨J,L,hJ,hJc,hLip,hJValue,hJDerivative⟩ :=
    exists_smooth_lipschitz_flux_agreeing_on_annulus (E := E n) p c B hc hB.le
  obtain ⟨KA,KF,hHolderA,hHolderF⟩ := exists_actual_smooth_flux_holder_data hK (convex_closedBall z R)
    v hv C β hβ hβ1.le hgrad J hJ γ hγ
  let a (i j : Fin n) (x : E n) := γ x*fderiv ℝ J (gradient v x) (EuclideanSpace.single j 1) i
  have ha (i j : Fin n) : ContinuousOn (a i j) K := (hHolderA i j).continuousOn hβ
  choose Bnd hBnd using fun i j => hK.exists_bound_of_continuousOn (ha i j)
  let Λ : ℝ := ∑ i : Fin n,∑ j : Fin n,max (Bnd i j) 0
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_right _ _))
  have hBound (x : E n) (hx : x ∈ K) (i j : Fin n) : ‖a i j x‖ ≤ Λ := by
    have hj : max (Bnd i j) 0 ≤ ∑ t : Fin n,max (Bnd i t) 0 :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
    have hi : (∑ t : Fin n,max (Bnd i t) 0) ≤ Λ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_right _ _)) (Finset.mem_univ i)
    exact (hBnd i j x hx).trans ((le_max_left _ _).trans (hj.trans hi))
  let α := uniformTensorLower p g0 c B
  have hα : 0 < α := uniformTensorLower_pos p g0 c B hp hg0 hc hB
  have hEll (x : E n) (hx : x ∈ K) (ξ : Fin n → ℝ) :
      α*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,a i j x*ξ j*ξ i := by
    let q : E n := WithLp.toLp 2 ξ
    have hγx : 0 ≤ γ x := (hγpos x hx).le
    have hco := (uniformTensor_coefficient_bounds p g0 (γ x) c B (γ x) hp hg0 hγx hc hB
      (gradient v x) (hγmin hx) le_rfl (hBand x hx).1 (hBand x hx).2).1
    have hnorm : ‖q‖^2=∑ i,ξ i*ξ i := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [q,pow_two]
    have hCoeff (i j : Fin n) : a i j x=
        fluxDerivative p (γ x) (gradient v x) (EuclideanSpace.single j 1) i := by
      dsimp only [a]
      rw [hJDerivative (gradient v x) (hBand x hx).1 (hBand x hx).2,
        fluxDerivative_weight p (γ x) (gradient v x) (EuclideanSpace.single j 1)]
      rfl
    have hmatrix : (∑ i,∑ j,a i j x*ξ j*ξ i)=
        ⟪q,fluxDerivative p (γ x) (gradient v x) q⟫_ℝ := by
      simp_rw [hCoeff]
      exact matrix_quadratic_eq_inner _ ξ
    calc
      α*(∑ i,ξ i*ξ i)=α*‖q‖^2 := by rw [hnorm]
      _ ≤ (γ x*‖gradient v x‖^(p-2)*min 1 (p-1))*‖q‖^2 :=
        mul_le_mul_of_nonneg_right hco (sq_nonneg _)
      _ ≤ ⟪q,fluxDerivative p (γ x) (gradient v x) q⟫_ℝ :=
        (fluxDerivative_bounds p (γ x) hγx (gradient v x) q (hne x hx)).1
      _ = _ := hmatrix.symm
  have hNativeGrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : E n → E n)
      =ᵐ[domainMeasure n Ω] gradient v := by
    have hdu := ae_all_iff.mpr fun i => wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn isOpen_ball
      (lowerOrderCLM (by omega : 1 ≤ 2) W) (hv.mono ball_subset_closedBall) hbase i
    filter_upwards [hdu,wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)] with x hx hrow
    exact PiLp.ext fun i => (hrow i).trans ((hx i).trans (PDE.gradient_apply_eq_partialDeriv v x i).symm)
  have hmem (i j : Fin n) : MemLp (a i j) ∞ (domainMeasure n Ω) :=
    memLp_top_of_bound ((ha i j).mono ball_subset_closedBall |>.aestronglyMeasurable isOpen_ball.measurableSet)
      Λ ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx => hBound x (ball_subset_closedBall hx) i j)
  let A (i j : Fin n) : DerivLp n ∞ Ω := (hmem i j).toLp _
  have hA (i j : Fin n) : (A i j : E n → ℝ) =ᵐ[domainMeasure n Ω] a i j := (hmem i j).coeFn_toLp
  have hANative (i j : Fin n) : (A i j : E n → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => γ x*jacobianMatrix J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j := by
    filter_upwards [hA i j,hNativeGrad] with x hx hgradx
    rw [hx,hgradx,jacobianMatrix_apply_eq_fderiv (hJ.differentiable (by simp) _)]
  have hzeroNative : HasZeroWeakDivergenceOn Ω (fun i x =>
      γ x*J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) := by
    apply hasZeroWeakDivergenceOn_congr_ae hzero
    intro i
    filter_upwards [hNativeGrad,ae_restrict_mem isOpen_ball.measurableSet] with x hx hmemx
    rw [hx,hJValue (gradient v x) (hBand x (ball_subset_closedBall hmemx)).1
      (hBand x (ball_subset_closedBall hmemx)).2]
    simp only [flux,one_mul,PiLp.smul_apply,smul_eq_mul]
    ring
  choose F hF hEquation using fun k => exists_actual_weighted_H2_linearized_divergence_load
    isOpen_ball isBounded_ball J (hJ.of_le (by simp)) L hLip γ hγ W A hANative hzeroNative k
  have hFRep (k i : Fin n) : (F k i : E n → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => -(PDE.partialDeriv k γ x)*J (gradient v x) i := by
    filter_upwards [hF k i,hNativeGrad] with x hx hgradx
    simpa only [hgradx] using hx
  obtain ⟨q,hq2,hq⟩ := exists_gradient_moser_sobolev_exponent n (Fact.out : 0 < n)
  exact contDiffOn_two_of_actual_H2_first_field_equations isOpen_ball hq2 hq W v
    (hv.mono ball_subset_closedBall) hbase A a F _ α Λ hα hΛ KA KF β hβ hβ1
      (fun i j => (hHolderA i j).mono ball_subset_closedBall) hA
      (fun x hx => hBound x (ball_subset_closedBall hx))
      (fun x hx => hEll x (ball_subset_closedBall hx))
      (fun k i => (hHolderF k i).mono ball_subset_closedBall) hFRep hEquation


end WeightedCalderon.CriticalRegularity
