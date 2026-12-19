module

public import GlobalBoundedCappedLimit
public import GlobalCappedFluxEquation

/-! The actually constructed globally bounded capped scalar limit satisfies
EVERY original compact-test equation, with integrability. This adapts the
accepted actual global cap-removal proof and retains its real global native
gradient bound, original minimum-exponent scalar/affine trace and genuine
source subsequence. No convergence or limit-PDE certificate is supplied.
Attribution: Analytic AI CappedOriginalGlobalEquation and genuine compact
source/DCT proof; new bound-preserving assembly Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem exists_actual_bounded_capped_scalar_limit_original_equation {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ (m+1))
    (p : ℝ) (hp : 1 < p) (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop) :
    ∃ (E0 N : ℝ) (U : ℕ → WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (φ : ℕ → ℕ)
      (Q W : WkpSpaceOn (m+1) 1 (cappedMinimumExponent p) (D.carrier : Set (Space (m+1)))),
      0 ≤ E0 ∧ 0 < N ∧ StrictMono φ ∧
      (wkpBaseCoordinateCLM Q : Space (m+1) → ℝ) =ᵐ[domainMeasure (m+1) D.carrier] f ∧
      (wkpGradientCLM Q : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure (m+1) D.carrier] gradient f ∧
      W - Q ∈ wkp0SubmoduleOn (n := (m+1)) (k := 1) (p := (cappedMinimumExponent p : ENNReal))
        (Ω := (D.carrier : Set (Space (m+1)))) ∧
      (∀ j, ∀ T : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (domainMeasure (m+1) D.carrier) ∧
        (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂domainMeasure (m+1) D.carrier) = 0) ∧
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure (m+1) D.carrier) ≤ E0) ∧
      MemLp (fun x => wkpGradientCLM W x) (ENNReal.ofReal p) (domainMeasure (m+1) D.carrier) ∧
      Integrable (fun x => ‖wkpGradientCLM W x‖ ^ p) (domainMeasure (m+1) D.carrier) ∧
      (∫ x, ‖wkpGradientCLM W x‖ ^ p ∂domainMeasure (m+1) D.carrier) ≤ E0 ∧
      (∀ᵐ x ∂domainMeasure (m+1) D.carrier,
        Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (wkpGradientCLM W x))) ∧
      (∀ᵐ x ∂domainMeasure (m+1) D.carrier,‖wkpGradientCLM W x‖ ≤ N) ∧
      (∀ ψ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))),
        Integrable (fun x => ⟪(γ x * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ)
          (domainMeasure (m+1) D.carrier) ∧
        (∫ x, ⟪(γ x * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ
          ∂domainMeasure (m+1) D.carrier) = 0) := by
  obtain ⟨E0, N, U, φ, Q, W, hE0, hN, hφ, hQbase, hQgrad, hWtrace, hweak, henergy, hWmem, hi, hI, hWlim,hWcap⟩ :=
    exists_actual_uniformly_bounded_capped_scalar_limit D hn p hp γ hγ f hf ε L hε hε1 hL hεlim hLlim
  obtain ⟨b, O, _, _, _, hb, hbc, hKO, hmatch, _, _, _, _⟩ := exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x)) =ᵐ[domainMeasure (m+1) D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  have hweakb j (T : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure (m+1) D.carrier) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure (m+1) D.carrier) = 0 := by
    obtain ⟨hit, hzt⟩ := hweak j T
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T =ᵐ[domainMeasure (m+1) D.carrier]
        nativeCappedFluxPair p γ (ε j) (L j) (U j) T := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hit.congr heq.symm, (integral_congr_ae heq).trans hzt⟩
  have hflux := global_capped_gradient_limit_original_flux_equation (by omega : 0 < (m+1))
    D.carrier.isOpen D.bounded D.nonempty p hp b hb hbc
    (ε ∘ φ) (L ∘ φ) (fun j => hε (φ j)) (fun j => hε1 (φ j)) (fun j => hL (φ j))
    (hεlim.comp hφ.tendsto_atTop) (hLlim.comp hφ.tendsto_atTop) (fun j => U (φ j))
    (fun j => hweakb (φ j)) E0 hE0 (fun j => henergy (φ j)) (fun x => wkpGradientCLM W x)
    (Lp.memLp (wkpGradientCLM W)).aestronglyMeasurable hWlim
  refine ⟨E0, N, U, φ, Q, W, hE0, hN, hφ, hQbase, hQgrad, hWtrace, hweak, henergy, hWmem, hi, hI, hWlim,hWcap,?_⟩
  intro ψ
  obtain ⟨hib, hzb⟩ := hflux ψ
  have heq : (fun x => ⟪(Real.exp (b x) * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ)
      =ᵐ[domainMeasure (m+1) D.carrier]
      (fun x => ⟪(γ x * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ) := by
    filter_upwards [hγeq] with x hx
    rw [hx]
  exact ⟨hib.congr heq, (integral_congr_ae heq).symm.trans hzb⟩


end WeightedCalderon.Extension
