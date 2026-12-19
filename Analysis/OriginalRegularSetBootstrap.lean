module

public import OriginalNoncriticalH2
public import OriginalInteriorHolder
public import OriginalContinuousInteriorFlux
public import NoncriticalH2HolderC2
public import NoncriticalSmoothBootstrap

/-!
# The actual original C1 weak representative is smooth on its true regular set

Actual original-data Holder bounds and the proved noncritical H2 seed are
constructed at each genuine nonzero-gradient point. A smaller actual closed
ball retains the gradient band, Holder exponent, H2 graph and exact weight.
The true weak equation supplies the flux identity. Genuine weak first-field
Schauder gives C2, then the previously checked autonomous bootstrap gives
C-infinity. The same original representative is used throughout; no H2,
C2, differentiated equation, Schauder budget or smoothness certificate is
assumed. The following final original-data wrapper constructs this C1
representative without any regularity premise.
Author: Codex AI; reused actual original PDE and pinned
PDEAtlas weak/Schauder/autonomous proofs retain their exact attributions.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open WeightedCalderon.NonlinearRegularity
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem original_C1_representative_is_smooth_on_actual_regular_set {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (v : Space n → ℝ) (hv : ContDiffOn ℝ 1 v (D.carrier : Set (Space n)))
    (ha : ContinuousOn (gradient v) (D.carrier : Set (Space n)))
    (hvu : v =ᵐ[volume.restrict D.carrier] u)
    (hag : gradient v =ᵐ[volume.restrict D.carrier] g) :
    let R : Set (Space n) := (D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}
    IsOpen R ∧ ContDiffOn ℝ (⊤ : ℕ∞) v R ∧ ContDiffOn ℝ (⊤ : ℕ∞) (gradient v) R := by
  letI : Fact (0 < n) := ⟨by omega⟩
  let Reg : Set (Space n) := (D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}
  have hReg : IsOpen Reg := ha.isOpen_inter_preimage D.carrier.isOpen isOpen_compl_singleton
  obtain ⟨b,O,_,_,_,hb,hbc,hKO,hmatch,_,_,_,_⟩ := exists_original_weight_global_log_bounds D γ hγ
  have hγmatch (x : Space n) (hx : x ∈ D.carrier) : Real.exp (b x)=γ x :=
    hmatch x (hKO (subset_closure hx))
  obtain ⟨Oγ,hclOγ,hγOγ⟩ := hγ.1
  have hγcont : ContinuousOn γ (D.carrier : Set (Space n)) :=
    hγOγ.continuousOn.mono (subset_closure.trans hclOγ)
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) v Reg := by
    intro z hz
    obtain ⟨S,hS,hSReg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hReg.mem_nhds hz)
    have hSΩ : closedBall z S ⊆ D.carrier := hSReg.trans inter_subset_left
    obtain ⟨r,H,β,hr,hrS,hβ,hβ1,hHolder⟩ :=
      original_continuous_weak_gradient_is_locally_holder D hn p hp γ hγ f hf u g hu ht
        (gradient v) ha hag z S hS hSΩ
    obtain ⟨s,hs,hsΩ,W,hWbase,hWgrad⟩ := original_noncritical_point_has_actual_local_H2_graph
      D hn p hp γ hγ f hf u g hu ht (gradient v) ha hag z S hS hSΩ hz.2
    let t := min s (min r S)/2
    have htpos : 0 < t := by dsimp only [t]; positivity
    have hts : t < s := by have := min_le_left s (min r S); dsimp only [t]; linarith
    have htr : t < r := by
      have := (min_le_right s (min r S)).trans (min_le_left r S)
      dsimp only [t]
      linarith
    have htS : t ≤ S := by
      have := (min_le_right s (min r S)).trans (min_le_right r S)
      dsimp only [t]
      linarith
    have hClosedReg : closedBall z t ⊆ Reg := (closedBall_subset_closedBall htS).trans hSReg
    have hClosedΩ : closedBall z t ⊆ D.carrier := hClosedReg.trans inter_subset_left
    have hClosedHolder : closedBall z t ⊆ ball z r := closedBall_subset_ball htr
    have hSmall : ball z t ⊆ ball z s := ball_subset_ball hts.le
    have hSmallΩ : ball z t ⊆ D.carrier := ball_subset_closedBall.trans hClosedΩ
    let Wt : WkpSpaceOn n 2 2 (ball z t) := restrictCLM isOpen_ball.measurableSet hSmall W
    have hWtbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) Wt) : Space n → ℝ)
        =ᵐ[domainMeasure n (ball z t)] v := by
      have hres := restrictCLM_apply_ae isOpen_ball.measurableSet hSmall W (baseIndex n 2)
      have hWb : (wkpBaseCoordinateCLM W : Space n → ℝ) =ᵐ[domainMeasure n (ball z s)] u := by
        simpa only [wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply] using! hWbase
      have hWt : (wkpBaseCoordinateCLM Wt : Space n → ℝ) =ᵐ[domainMeasure n (ball z t)]
          wkpBaseCoordinateCLM W := hres
      have hall := hWt.trans ((hWb.filter_mono (ae_mono (domainMeasure_le hSmall))).trans
        (hvu.symm.filter_mono (ae_mono (domainMeasure_le hSmallΩ))))
      simpa only [wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply] using! hall
    let Ot : TopologicalSpace.Opens (Space n) := ⟨ball z t,isOpen_ball⟩
    have hzeroOld : HasZeroWeakDivergenceOn (ball z t) (fun i x => flux p (γ x) (gradient v x) i) :=
      original_continuous_weak_gradient_has_local_flux_equation D p hp γ u g hu Ot hSmallΩ
        (hγcont.mono hSmallΩ) (gradient v) (ha.mono hSmallΩ)
          (hag.filter_mono (ae_mono (domainMeasure_le hSmallΩ)))
    have hzero : HasZeroWeakDivergenceOn (ball z t)
        (fun i x => flux p (Real.exp (b x)) (gradient v x) i) := by
      apply hasZeroWeakDivergenceOn_congr_ae hzeroOld
      intro i
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      rw [hγmatch x (hSmallΩ hx)]
    have hC2 : ContDiffOn ℝ 2 v (ball z t) := contDiffOn_two_of_actual_noncritical_H2_holder
      z t htpos p hp (fun x => Real.exp (b x)) v hb.exp (fun x _ => Real.exp_pos _)
        (hv.mono hClosedΩ) H β hβ hβ1 (hHolder.mono hClosedHolder)
          (fun x hx => (hClosedReg hx).2) Wt hWtbase hzero
    have hSmoothBall : ContDiffOn ℝ (⊤ : ℕ∞) v (ball z t) :=
      contDiffOn_infty_of_noncritical_weighted_pLaplace (ball z t) isOpen_ball p hp
        (fun x => Real.exp (b x)) v hb.exp (fun x _ => Real.exp_pos _) hC2
          (fun x hx => (hClosedReg (ball_subset_closedBall hx)).2) hzero
    exact (hSmoothBall.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self htpos))).contDiffWithinAt
  exact ⟨hReg,hSmooth,gradient_contDiffOn_infty Reg hReg v hSmooth⟩


end WeightedCalderon.CriticalRegularity
