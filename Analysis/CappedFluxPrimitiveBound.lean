module

public import CappedFluxPrimitive
public import CappedFullNativeStructure

/-!
# Uniform actual L-infinity classes for the normalized H1 flux primitive

The H1 primitive and all first weak derivatives are genuinely constructed.
The true capped flux growth bound and compact logarithmic-weight bound
supply one outside constant before every regularization, amplitude and
native state. Actual L-infinity equivalence classes are constructed from
these a.e. bounds and represent the H1 primitive bases. This bound works
for all p>1, including the singular range; it asserts no uniform upper
bound for the singular derivative tensor. Assembly: Codex AI, reusing
pinned Mathlib Lp.toLp and the proved actual constitutive growth bounds.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_uniform_actual_capped_normalized_H1_flux_primitive {n : ℕ}
    (p B : ℝ) (hp : 1 < p)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ C : ℝ,0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},IsOpen Ω → Bornology.IsBounded Ω →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ W : WkpSpaceOn n 2 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ μ) →
      ∃ (H : Fin n → WkpSpaceOn n 1 2 Ω) (P : Fin n → DerivLp n ∞ Ω),
        (∀ j,(wkpBaseCoordinateCLM (H j) : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n Ω] fun x => Real.exp (b x)*
            (cappedScaleNormalizedFlux p μ ε L
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) j) ∧
        (∀ j k,(wkpCoordinateCLM (singleDerivIndex n k) (H j) : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n Ω] fun x =>
            Real.exp (b x)*(((ε+μ^2)^((p-2)/2))⁻¹*
              fderiv ℝ (cappedRegularizedFlux p 1 ε L)
                (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
                (wkpGradientCLM (partialDerivCLM k W) x) j)+
            PDE.partialDeriv k b x*wkpBaseCoordinateCLM (H j) x) ∧
        (∀ j,(P j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM (H j)) ∧
        (∀ j,‖P j‖ ≤ C*μ) := by
  obtain ⟨Cflux,hCflux,hFlux⟩ :=
    exists_uniform_normalized_capped_flux_bound (E := EuclideanSpace ℝ (Fin n)) p B hp
  obtain ⟨B0,B1,hB0,hB1,hbounds⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  let C := Real.exp B0*Cflux
  have hC : 0 < C := mul_pos (Real.exp_pos _) hCflux
  have hExp (x : EuclideanSpace ℝ (Fin n)) : ‖Real.exp (b x)‖ ≤ Real.exp B0 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbounds x).1)
  refine ⟨C,hC,?_⟩
  intro Ω hΩ hΩb μ ε L hμ hμB hε hL W hg
  obtain ⟨H,hBase,hD⟩ := exists_actual_capped_normalized_H1_flux_primitive
    hΩ hΩb p μ ε L hp hε (zero_lt_one.trans_le hL) b hb hbc W
  have hCap (j : Fin n) : ∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM (H j) x‖ ≤ C*μ := by
    filter_upwards [hBase j,hg] with x hx hgx
    rw [hx,norm_mul]
    have hf := hFlux μ ε L hμ hμB hε hL
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) hgx
    have hc := (PiLp.norm_apply_le (cappedScaleNormalizedFlux p μ ε L
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) j).trans hf
    calc
      _ ≤ Real.exp B0*(Cflux*μ) := mul_le_mul (hExp x) hc (norm_nonneg _) (Real.exp_pos _).le
      _ = C*μ := by dsimp [C]; ring
  have hMem (j : Fin n) : MemLp (wkpBaseCoordinateCLM (H j) : EuclideanSpace ℝ (Fin n) → ℝ)
      ∞ (domainMeasure n Ω) :=
    memLp_top_of_bound (Lp.memLp (wkpBaseCoordinateCLM (H j))).aestronglyMeasurable (C*μ) (hCap j)
  let P (j : Fin n) : DerivLp n ∞ Ω := (hMem j).toLp _
  have hRep (j : Fin n) : (P j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM (H j) := (hMem j).coeFn_toLp
  refine ⟨H,P,hBase,hD,hRep,?_⟩
  intro j
  apply Lp.norm_top_le_of_ae_bound (mul_nonneg hC.le hμ.le)
  filter_upwards [hRep j,hCap j] with x hx hcx
  rwa [hx]


end WeightedCalderon.CriticalRegularity
