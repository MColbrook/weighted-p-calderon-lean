module

public import ActualCappedInteriorGlobalRepresentative
public import UniformSmoothChartDerivativeHolder

/-! The actual capped PDE constructs ONE global C1 scalar and continuous
gradient, with a genuine uniform normalized derivative Holder bound in a
fixed smooth chart. Both the physical regularity and its actual chart
transport are derived, including local pointwise norm caps from true AE caps.
No C1, derivative Holder or chart budget is a supplied certificate.
All constants precede regularizations, states, centres, radii and local
amplitudes. This is still an INTERIOR capped result.
Codex AI. -/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem exists_actual_capped_global_C1_uniform_chart_holder_representative {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hS : ContDiff ℝ ∞ S) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ (R0 η : ℝ) (C a : ℝ≥0), 0 < R0 ∧ R0 ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      0 < C ∧ 0 < a ∧ a < 1 ∧
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContinuousOn v Ω ∧ ContinuousOn G Ω ∧ ContDiffOn ℝ 1 v Ω ∧
      v =ᵐ[volume.restrict Ω] wkpBaseCoordinateCLM U ∧
      G =ᵐ[volume.restrict Ω] wkpGradientCLM U ∧
      (∀ x ∈ Ω, HasFDerivAt v (innerSL ℝ (G x)) x) ∧
      (∀ x ∈ Ω, ‖G x‖ ≤ Ncap) ∧
      ∀ (y : EuclideanSpace ℝ (Fin n)) (R : ℝ), y ∈ K → 0 < R → R ≤ R0 →
      closedBall (S y) R ⊆ Ω → ∀ μ : ℝ, 0 < μ →
      (∀ᵐ x ∂domainMeasure n (ball (S y) R), ‖wkpGradientCLM U x‖ ≤ μ) →
      (∀ x ∈ ball y (η*R), DifferentiableAt ℝ (v ∘ S) x) ∧
      HolderOnWith (Real.toNNReal ((C : ℝ)*μ/R^(a : ℝ))) a
        (fderiv ℝ (v ∘ S)) (ball y (η*R)) := by
  classical
  obtain ⟨Rint,Cint,a,hRint,hRint1,hCint,ha,ha1,hGlobal⟩ :=
    exists_actual_global_capped_C1_uniform_local_holder_representative hΩ hΩb hΩne
      p θ hp hθ hθ1 b hb hbc Ncap hNcap E0 hE0 hq2 hq hθk hkk hk1
  obtain ⟨Rchart,η,Cchart,hRchart,hRchart1,hη,hη1,hChart⟩ :=
    exists_uniform_actual_smooth_chart_normalized_fderiv_holder S hS K hK Cint 1 a ha1.le
  let R0 : ℝ := min Rint Rchart
  refine ⟨R0,η,Cchart+1,a,lt_min hRint hRchart,
    (min_le_left _ _).trans hRint1,hη,hη1,by positivity,ha,ha1,?_⟩
  intro ε L hε hε1 hL U hweak henergy hcapN
  obtain ⟨v,G,hv,hG,hC1,hva,hGa,hD,hGcap,hHolder⟩ :=
    hGlobal ε L hε hε1 hL U hweak henergy hcapN
  refine ⟨v,G,hv,hG,hC1,hva,hGa,hD,hGcap,?_⟩
  intro y R hy hR hRR0 hClosed μ hμ hCapLocal
  have hBallΩ : ball (S y) R ⊆ Ω := ball_subset_closedBall.trans hClosed
  have hInner : ball (S y) (R/2048) ⊆ ball (S y) R := ball_subset_ball (by linarith)
  have hA : ∀ᵐ x ∂volume.restrict (ball (S y) R),
      ‖G x-(0 : EuclideanSpace ℝ (Fin n))‖ ≤ μ := by
    filter_upwards [hGa.filter_mono (ae_mono (Measure.restrict_mono hBallΩ le_rfl)),
      hCapLocal] with x hx hc
    simpa only [hx,sub_zero] using hc
  have hGlocal := continuousOn_ball_norm_bound_of_ae G (S y) R
    (hG.mono hBallΩ) 0 μ hA
  have hMu : ∀ x ∈ ball (S y) (R/2048), ‖fderiv ℝ v x‖ ≤ (1 : ℝ)*μ := by
    intro x hx
    rw [(hD x (hBallΩ (hInner hx))).fderiv,innerSL_apply_norm]
    simpa only [one_mul,sub_zero] using hGlocal x (hInner hx)
  obtain ⟨hDiff,hBound⟩ := hChart v y R μ hy hR
    (hRR0.trans (min_le_right _ _)) hμ
    (fun x hx => (hD x (hBallΩ (hInner hx))).differentiableAt)
    (hHolder (S y) R hR (hRR0.trans (min_le_left _ _)) hClosed μ hμ hCapLocal) hMu
  refine ⟨hDiff,?_⟩
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx z hz
  have hh : ‖fderiv ℝ (v ∘ S) x-fderiv ℝ (v ∘ S) z‖ ≤
      (Real.toNNReal ((Cchart : ℝ)*μ/R^(a : ℝ)) : ℝ)*dist x z^(a : ℝ) := by
    simpa only [dist_eq_norm] using hBound.dist_le hx hz
  apply hh.trans
  apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
  have hleft : 0 ≤ (Cchart : ℝ)*μ/R^(a : ℝ) := by positivity
  have hright : 0 ≤ ((Cchart+1 : ℝ≥0) : ℝ)*μ/R^(a : ℝ) := by positivity
  rw [Real.coe_toNNReal _ hleft,Real.coe_toNNReal _ hright]
  apply div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
  apply mul_le_mul_of_nonneg_right ?_ hμ.le
  simp only [NNReal.coe_add,NNReal.coe_one]
  linarith

end WeightedCalderon.CriticalRegularity
