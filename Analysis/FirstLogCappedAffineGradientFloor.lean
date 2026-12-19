module
public import FirstLogCappedC1HolderRepresentative
public import AffineApproximationGradientFloor
/-! First-log uniform adaptation by Codex AI of the attributed Root
actual unknown-gradient floor from the actual capped PDE and AE affine values.
Codex AI; reuses the attributed cap-bounded interior PDE and genuine affine
interpolation proofs. No C1, Holder or unknown-floor certificate is input. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem exists_first_log_uniform_capped_affine_gradient_floor
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p J0 J1 : ℝ) (hp : 1<p) (hJ1 : 0≤J1)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0≤E0)
    {q : ENNReal} (hq2 : 2<q)
    (hq : q≤(if 2<n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    (aDatum : ℝ) (haDatum : 0<aDatum) :
    ∃ (R0 : ℝ) (C a : ℝ≥0) (η : ℝ),
      0<R0 ∧ R0≤1 ∧ 0<C ∧ 0<a ∧ a<1 ∧ 0<η ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
          ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0<R),R≤R0 →
      closedBall z R⊆Ω → ∀ μ : ℝ,0<μ →
      (∀ᵐ x ∂domainMeasure n (ball z R),‖wkpGradientCLM U x‖≤μ) →
      ∀ (φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ),
      (∀ᵐ x ∂volume.restrict (ball z (R/2048)),
        ‖wkpBaseCoordinateCLM U x - c - φ (x-z)‖≤η*μ*R) →
      aDatum*μ≤‖φ‖ →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      Continuous v ∧ Continuous G ∧ ContDiffOn ℝ 1 v (ball z (R/256)) ∧
      v =ᵐ[volume.restrict (ball z (R/256))] wkpBaseCoordinateCLM U ∧
      G =ᵐ[volume.restrict (ball z (R/256))] wkpGradientCLM U ∧
      (∀ x∈ball z (R/256),HasFDerivAt v (innerSL ℝ (G x)) x) ∧
      HolderOnWith (Real.toNNReal ((C : ℝ)*μ/R^(a : ℝ))) a
        (fderiv ℝ v) (ball z (R/2048)) ∧
      (aDatum/2)*μ≤‖G z‖ := by
  obtain ⟨R0,C,a,hR0,hR01,hC,ha,ha1,hRep⟩ :=
    exists_first_log_uniform_capped_C1_holder_representative
      p Ncap J0 J1 hp hNcap hJ1 hq2 hq
  obtain ⟨η,hη,hFloor⟩ :=
    exists_uniform_affine_approximation_gradient_floor
      (E := EuclideanSpace ℝ (Fin n)) C a ha aDatum haDatum
  refine ⟨R0,C,a,η/2048,hR0,hR01,hC,ha,ha1,(by positivity),?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U hWeak hEnergy hCap z R hR hRR0 hBall μ hmu hLocal φ c hValue hDatum
  obtain ⟨v,G,hv,hG,hvC,hva,hGa,hvd,hHolder⟩ :=
    hRep hΩ hΩb b hb hbc hb0 hb1 ε L hε hε1 hL U hWeak hCap z R hR hRR0 hBall μ hmu hLocal
  let r : ℝ := R/2048
  have hr : 0<r := by dsimp only [r];positivity
  have hSub : ball z r⊆ball z (R/256) := ball_subset_ball (by dsimp only [r];linarith)
  have hDiff : ∀ x∈ball z r,DifferentiableAt ℝ v x :=
    fun x hx => (hvd x (hSub hx)).differentiableAt
  have hCoeff : (C : ℝ)*μ/R^(a : ℝ)≤(C : ℝ)*μ/r^(a : ℝ) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hr _)).mpr
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.le (by dsimp only [r];linarith) a.coe_nonneg) (by positivity)
  have hHolderSmall : HolderOnWith
      (NNReal.mk ((C : ℝ)*μ/r^(a : ℝ)) (by positivity)) a
      (fderiv ℝ v) (ball z r) := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hbnd := hHolder.dist_le hx hy
    change dist (fderiv ℝ v x) (fderiv ℝ v y)≤
      (Real.toNNReal ((C : ℝ)*μ/R^(a : ℝ)) : ℝ)*dist x y^(a : ℝ) at hbnd
    rw [Real.coe_toNNReal _ (by positivity)] at hbnd
    have hNorm : ‖fderiv ℝ v x - fderiv ℝ v y‖≤
        ((C : ℝ)*μ/R^(a : ℝ))*dist x y^(a : ℝ) := by
      simpa only [dist_eq_norm] using hbnd
    exact hNorm.trans
      (mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg (dist_nonneg) _))
  have hValueAE : ∀ᵐ x ∂volume.restrict (ball z r),
      ‖v x - c - φ (x-z)‖≤η*μ*r := by
    filter_upwards [hValue,hva.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl))]
      with x hx hvx
    rw [hvx]
    exact hx.trans_eq (by dsimp only [r];ring)
  have hValueAll : ∀ x∈ball z r,‖v x - c - φ (x-z)‖≤η*μ*r := by
    have hCont : Continuous (fun x => v x - c - φ (x-z)) :=
      (hv.sub continuous_const).sub (φ.continuous.comp (continuous_id.sub continuous_const))
    have hBound := continuousOn_ball_norm_bound_of_ae
      (fun x => v x - c - φ (x-z)) z r hCont.continuousOn 0 (η*μ*r)
      (by simpa only [sub_zero] using hValueAE)
    simpa only [sub_zero] using hBound
  have hFloorActual := hFloor v φ c z r μ hr hmu hDiff hHolderSmall hValueAll hDatum
  rw [(hvd z (mem_ball_self (by positivity))).fderiv,innerSL_apply_norm] at hFloorActual
  exact ⟨v,G,hv,hG,hvC,hva,hGa,hvd,hHolder,hFloorActual⟩

end WeightedCalderon.CriticalRegularity
