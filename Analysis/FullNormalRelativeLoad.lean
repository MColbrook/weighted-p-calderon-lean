module

public import FullNormalLoadBounds

/-! Actual constitutive-relative budget for the constructed normal load.
The own negative-divergence source is zero only on the displayed core.
Actual L2 representatives, transverse datum Hessians, both genuine
position-chain families and the literal coefficient entries give the
uniform sigma*(mu+1) bound, with exact finite dimension factors.
No transformed load bound or unknown derivative estimate is assumed.
This finite native algebra is applied after the true chart calculus
supplies the displayed literal term bounds. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem nativeFullNormalLoad_relative_bound_on {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (H : WkpSpaceOn n 2 2 Ω)
    (f : DerivLp n 2 Ω) (GQ GS : Fin n → Fin n → DerivLp n 2 Ω) (k : Fin n)
    (Λ H0 C σ μ : ℝ) (hΛ : 0≤Λ) (hH0 : 0≤H0) (hC : 0≤C) (hσ : 0≤σ) (hμ : 0≤μ)
    (hf : ∀ᵐ x ∂domainMeasure n Ω,x ∈ E → f x=0)
    (hB : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,x ∈ E → |B i j x|≤Λ*σ)
    (hH : ∀ l j,∀ᵐ x ∂domainMeasure n Ω,x ∈ E → |nativeTangentDatumRow H k l j x|≤H0)
    (hQ : ∀ i l,∀ᵐ x ∂domainMeasure n Ω,x ∈ E → |GQ i l x|≤C*σ*μ)
    (hS : ∀ i l,∀ᵐ x ∂domainMeasure n Ω,x ∈ E → |GS i l x|≤C*σ*μ) :
    ∀ᵐ x ∂domainMeasure n Ω,x ∈ E → ∀ i : Fin n,
      ‖nativeFullNormalLoad B H f GQ GS k i x‖≤
        ((((n : ℝ)^2+n)*Λ*H0)+((n : ℝ)+2)*C)*σ*(μ+1) := by
  let D0 : ℝ := ((n : ℝ)^2+n)*Λ*H0
  let D1 : ℝ := ((n : ℝ)+2)*C
  have hD0 : 0≤D0 := by dsimp only [D0];positivity
  have hD1 : 0≤D1 := by dsimp only [D1];positivity
  have hGrowth : D0+D1*μ≤(D0+D1)*(μ+1) := by
    nlinarith only [hD0,hD1,mul_nonneg hD0 hμ]
  have hb := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hB i))
  have hh := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hH i))
  have hq := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hQ i))
  have hs := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hS i))
  filter_upwards [nativeFullNormalLoad_apply_ae B H f GQ GS k,hf,hb,hh,hq,hs]
    with x hrep hfx hbx hhx hqx hsx hx i
  have hv := fullNormalLoadValue_bound
    (fun a b => B a b x) (fun a b => nativeTangentDatumRow H k a b x)
    (fun a b => GQ a b x) (fun a b => GS a b x) k i
    (Λ*σ) H0 (C*σ*μ) (mul_nonneg hΛ hσ) hH0 (by positivity)
    (fun a b => hbx a b hx) (fun a b => hhx a b hx)
    (fun a b => hqx a b hx) (fun a b => hsx a b hx)
  rw [Real.norm_eq_abs,hrep i,hfx hx]
  calc
    _ ≤ (((n : ℝ)^2+n)*(Λ*σ)*H0)+((n : ℝ)+2)*(C*σ*μ) := hv
    _ = σ*(D0+D1*μ) := by dsimp only [D0,D1];ring
    _ ≤ σ*((D0+D1)*(μ+1)) := mul_le_mul_of_nonneg_left hGrowth hσ
    _ = _ := by dsimp only [D0,D1];ring

end WeightedCalderon.CriticalRegularity
