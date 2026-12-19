module

public import CappedOriginalIdentifiedGradient
public import GlobalCappedFluxEquation

/-!
# Actual original-data global scalar limit with the original weighted flux equation

The actual native global scalar graph, its identified original Lp gradient,
original energy, actual q=min(p,2) affine trace and genuine capped source
sequence are retained. Every compact smooth original weighted p-flux test
is integrable and zero on the complete domain. The original-p scalar/trace
upgrade and arbitrary-background C1/boundary regularity remain separate.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem exists_original_data_scalar_limit_with_original_global_equation {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop) :
    ∃ (E0 : ℝ) (U : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (φ : ℕ → ℕ)
      (Q W : WkpSpaceOn n 1 (cappedMinimumExponent p) (D.carrier : Set (Space n))),
      0 ≤ E0 ∧ StrictMono φ ∧
      (wkpBaseCoordinateCLM Q : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f ∧
      (wkpGradientCLM Q : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f ∧
      W - Q ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := (cappedMinimumExponent p : ENNReal))
        (Ω := (D.carrier : Set (Space n))) ∧
      (∀ j, ∀ T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
        (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0) ∧
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n D.carrier) ≤ E0) ∧
      MemLp (fun x => wkpGradientCLM W x) (ENNReal.ofReal p) (domainMeasure n D.carrier) ∧
      Integrable (fun x => ‖wkpGradientCLM W x‖ ^ p) (domainMeasure n D.carrier) ∧
      (∫ x, ‖wkpGradientCLM W x‖ ^ p ∂domainMeasure n D.carrier) ≤ E0 ∧
      (∀ᵐ x ∂domainMeasure n D.carrier,
        Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (wkpGradientCLM W x))) ∧
      (∀ ψ : TestFunctionOn n (D.carrier : Set (Space n)),
        Integrable (fun x => ⟪(γ x * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ)
          (domainMeasure n D.carrier) ∧
        (∫ x, ⟪(γ x * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ
          ∂domainMeasure n D.carrier) = 0) := by
  obtain ⟨E0, U, φ, Q, W, hE0, hφ, hQbase, hQgrad, hWtrace, hweak, henergy, hWmem, hi, hI, hWlim⟩ :=
    exists_original_data_scalar_limit_with_identified_p_gradient D hn p hp γ hγ f hf ε L hε hε1 hL hεlim hLlim
  obtain ⟨b, O, _, _, _, hb, hbc, hKO, hmatch, _, _, _, _⟩ := exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x)) =ᵐ[domainMeasure n D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  have hweakb j (T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0 := by
    obtain ⟨hit, hzt⟩ := hweak j T
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T =ᵐ[domainMeasure n D.carrier]
        nativeCappedFluxPair p γ (ε j) (L j) (U j) T := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hit.congr heq.symm, (integral_congr_ae heq).trans hzt⟩
  have hflux := global_capped_gradient_limit_original_flux_equation (by omega : 0 < n)
    D.carrier.isOpen D.bounded D.nonempty p hp b hb hbc
    (ε ∘ φ) (L ∘ φ) (fun j => hε (φ j)) (fun j => hε1 (φ j)) (fun j => hL (φ j))
    (hεlim.comp hφ.tendsto_atTop) (hLlim.comp hφ.tendsto_atTop) (fun j => U (φ j))
    (fun j => hweakb (φ j)) E0 hE0 (fun j => henergy (φ j)) (fun x => wkpGradientCLM W x)
    (Lp.memLp (wkpGradientCLM W)).aestronglyMeasurable hWlim
  refine ⟨E0, U, φ, Q, W, hE0, hφ, hQbase, hQgrad, hWtrace, hweak, henergy, hWmem, hi, hI, hWlim, ?_⟩
  intro ψ
  obtain ⟨hib, hzb⟩ := hflux ψ
  have heq : (fun x => ⟪(Real.exp (b x) * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ)
      =ᵐ[domainMeasure n D.carrier]
      (fun x => ⟪(γ x * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ) := by
    filter_upwards [hγeq] with x hx
    rw [hx]
  exact ⟨hib.congr heq, (integral_congr_ae heq).symm.trans hzb⟩


end WeightedCalderon.CriticalRegularity
