module

public import FirstLogCappedChartUniformRepresentative
public import ActualCappedInteriorGlobalRepresentative
public import UniformSmoothChartDerivativeHolder

/-! First-log uniform adaptation by Codex AI with constants before EVERY coefficient and only physical-domain first jets; attributed original proof. The actual capped PDE normalized chart Holder estimate holds for EVERY
true C1 representative of the SAME weak base. Open-positive-volume uniqueness
proves physical equality, actual open germs prove equality of chart Frechet
derivatives, and the actual Holder bound transfers unchanged. All constants
precede every representative and state. The open chart-image condition remains
explicit and is discharged by the true source/upper geometry.
Codex AI. -/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem exists_first_log_uniform_capped_chart_holder_for_every_true_C1_representative {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hS : ContDiff ℝ ∞ S) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ (R0 η : ℝ) (C a : ℝ≥0), 0 < R0 ∧ R0 ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      0 < C ∧ 0 < a ∧ a < 1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 v Ω →
      v =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM U →
      ∀ (y : EuclideanSpace ℝ (Fin n)) (R : ℝ), y ∈ K → 0 < R → R ≤ R0 →
      closedBall (S y) R ⊆ Ω → ∀ μ : ℝ, 0 < μ →
      (∀ᵐ x ∂domainMeasure n (ball (S y) R), ‖wkpGradientCLM U x‖ ≤ μ) →
      ∀ T : Set (EuclideanSpace ℝ (Fin n)),IsOpen T → T ⊆ ball y (η*R) →
      MapsTo S T Ω →
      HolderOnWith (Real.toNNReal ((C : ℝ)*μ/R^(a : ℝ))) a
        (fderiv ℝ (v ∘ S)) T := by
  classical
  obtain ⟨R0,η,C,a,hR0,hR01,hη,hη1,hC,ha,ha1,hGlobal⟩ :=
    exists_first_log_uniform_capped_global_C1_chart_holder_representative hΩ hΩb hΩne
      S hS K hK p θ hp hθ hθ1 J0 J1 hJ1 Ncap hNcap E0 hE0 hq2 hq hθk hkk hk1
  refine ⟨R0,η,C,a,hR0,hR01,hη,hη1,hC,ha,ha1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U hWeak hEnergy hCap v hv hva y R hy hR hRR0 hClosed μ hμ hLocal
    T hT hTBall hMap
  obtain ⟨v0,G0,hv0,hG0,hC10,hva0,hGa0,hDv0,hGcap0,hChart⟩ :=
    hGlobal b hb hbc hb0 hb1 ε L hε hε1 hL U hWeak hEnergy hCap
  have hEq : EqOn v v0 Ω :=
    Measure.eqOn_open_of_ae_eq (hva.trans hva0.symm) hΩ hv.continuousOn hv0
  have hFDEq (x) (hx : x ∈ T) : fderiv ℝ (v ∘ S) x = fderiv ℝ (v0 ∘ S) x := by
    have he : (v ∘ S) =ᶠ[nhds x] (v0 ∘ S) := by
      filter_upwards [hT.mem_nhds hx] with z hz
      exact hEq (hMap hz)
    exact (he.fderiv (𝕜 := ℝ)).self_of_nhds
  obtain ⟨hDiff,hHolder⟩ := hChart y R hy hR hRR0 hClosed μ hμ hLocal
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx z hz
  rw [hFDEq x hx,hFDEq z hz]
  simpa only [dist_eq_norm] using hHolder.dist_le (hTBall hx) (hTBall hz)

end WeightedCalderon.CriticalRegularity
