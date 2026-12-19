module

public import NativeAffineExponentUpgrade
public import GlobalBoundedOriginalEquation
public import SmoothClosureW1p
public import GeometricTrace

/-! The actual globally bounded capped limit belongs to the GENUINE original-p
scalar and affine zero-trace graph, with original compact-test PDE. The
proved native exponent upgrade constructs value and trace membership,
including p>2; AE coordinate uniqueness preserves the global gradient cap.
No p-trace, convergence, gradient or limit-PDE certificate is supplied.
Adapted with attribution from Analytic AI CappedOriginalPGraph and actual
native trace/exponent proof; new bound-preserving assembly Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

theorem exists_actual_bounded_capped_limit_original_p_graph {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j) :
    Tendsto ε atTop (𝓝 0) → Tendsto L atTop atTop →
    ∃ (E0 N : ℝ) (U : ℕ → WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (φ : ℕ → ℕ)
      (P V : WkpSpaceOn n 1 (ENNReal.ofReal p) (D.carrier : Set (Space n))),
      0 ≤ E0 ∧ 0 < N ∧ StrictMono φ ∧
      (wkpBaseCoordinateCLM P : Space n → ℝ) =ᵐ[domainMeasure n D.carrier] f ∧
      (wkpGradientCLM P : Space n → Space n) =ᵐ[domainMeasure n D.carrier] gradient f ∧
      V-P ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := ENNReal.ofReal p)
        (Ω := (D.carrier : Set (Space n))) ∧
      (∀ j, ∀ T : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (domainMeasure n D.carrier) ∧
        (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂domainMeasure n D.carrier) = 0) ∧
      (∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n D.carrier) ≤ E0) ∧
      Integrable (fun x => ‖wkpGradientCLM V x‖ ^ p) (domainMeasure n D.carrier) ∧
      (∫ x, ‖wkpGradientCLM V x‖ ^ p ∂domainMeasure n D.carrier) ≤ E0 ∧
      (∀ᵐ x ∂domainMeasure n D.carrier,
        Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (wkpGradientCLM V x))) ∧
      (∀ᵐ x ∂domainMeasure n D.carrier,‖wkpGradientCLM V x‖ ≤ N) ∧
      (∀ ψ : TestFunctionOn n (D.carrier : Set (Space n)),
        Integrable (fun x => ⟪(γ x * ‖wkpGradientCLM V x‖ ^ (p - 2)) • wkpGradientCLM V x, gradient ψ.1.toFun x⟫_ℝ)
          (domainMeasure n D.carrier) ∧
        (∫ x, ⟪(γ x * ‖wkpGradientCLM V x‖ ^ (p - 2)) • wkpGradientCLM V x, gradient ψ.1.toFun x⟫_ℝ
          ∂domainMeasure n D.carrier) = 0) := by
  intro hεlim hLlim
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  letI := D.geometricAtlas
  letI : IsFiniteMeasure (domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := ⟨by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_apply_univ] using
      D.bounded.measure_lt_top (μ := volume)⟩
  obtain ⟨E0,N,U,φ,Q,W,hE0,hN,hφ,hQbase,hQgrad,hW0,hweak,henergy,hWmem,hi,hI,hWlim,hWcap,hflux⟩ :=
    exists_actual_bounded_capped_scalar_limit_original_equation D hn p hp γ hγ f hf
      ε L hε hε1 hL hεlim hLlim
  have hfmem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens (Space (m+1))) (subset_univ _) f hf.contDiffOn
  let P := hfmem.toAtlasSobolev
  have hPbase : (wkpBaseCoordinateCLM P : Space (m+1) → ℝ) =ᵐ[domainMeasure (m+1) D.carrier] f :=
    hfmem.toAtlasSobolev_value_ae
  have hPgrad : (wkpGradientCLM P : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure (m+1) D.carrier] gradient f :=
    hfmem.toAtlasSobolev_gradient_ae
  have hPQ (b : DerivIndex (m+1) 1) :
      (wkpCoordinateCLM b P : Space (m+1) → ℝ) =ᵐ[domainMeasure (m+1) D.carrier]
        (wkpCoordinateCLM b Q : Space (m+1) → ℝ) := by
    rcases b.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
    · exact hPbase.trans hQbase.symm
    · filter_upwards [wkpGradientCLM_apply_ae P, wkpGradientCLM_apply_ae Q, hPgrad, hQgrad]
        with x hp' hq' hpf hqf
      exact (hp' i).symm.trans (by rw [hpf,hqf]) |>.trans (hq' i)
  obtain ⟨V,hV0,hVrow⟩ := exists_native_affine_minimum_exponent_upgrade hn D.bounded p hp Q W P hPQ hW0 hWmem
  have hVW := native_gradient_eq_ae_of_coordinate_eq_ae V W hVrow
  have hnorm : (fun x => ‖wkpGradientCLM V x‖ ^ p) =ᵐ[domainMeasure (m+1) D.carrier]
      (fun x => ‖wkpGradientCLM W x‖ ^ p) := by
    filter_upwards [hVW] with x hx
    rw [hx]
  have hVcap : ∀ᵐ x ∂domainMeasure (m+1) D.carrier,‖wkpGradientCLM V x‖ ≤ N := by
    filter_upwards [hVW,hWcap] with x hx hn
    simpa only [hx] using hn
  refine ⟨E0,N,U,φ,P,V,hE0,hN,hφ,hPbase,hPgrad,hV0,hweak,henergy,
    hi.congr hnorm.symm,(integral_congr_ae hnorm).trans_le hI,?_,hVcap,?_⟩
  · filter_upwards [hWlim,hVW] with x hx heq
    simpa only [heq] using hx
  · intro ψ
    obtain ⟨hit,hzt⟩ := hflux ψ
    have heq : (fun x => ⟪(γ x * ‖wkpGradientCLM V x‖ ^ (p - 2)) • wkpGradientCLM V x, gradient ψ.1.toFun x⟫_ℝ)
        =ᵐ[domainMeasure (m+1) D.carrier]
        (fun x => ⟪(γ x * ‖wkpGradientCLM W x‖ ^ (p - 2)) • wkpGradientCLM W x, gradient ψ.1.toFun x⟫_ℝ) := by
      filter_upwards [hVW] with x hx
      rw [hx]
    exact ⟨hit.congr heq.symm,(integral_congr_ae heq).trans hzt⟩


end WeightedCalderon.Extension
