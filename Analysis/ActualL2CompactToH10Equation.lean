module
public import NativeLipschitzFluxUnweighting
/-! Actual L2 compact-test equation extends to EVERY native H10 test.
The extension uses genuine denseRange of compact tests and one bounded
Hilbert pairing. No change of exponent or unsupported test-space inclusion
is used. PDEAtlas native density and Mathlib L2 reuse; Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem actual_native_H10_zero_flux_of_L2_compact_tests {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hq : MemLp q 2 (domainMeasure n Ω))
    (hcompact : ∀ φ : TestFunctionOn n Ω,
      (∫ x,⟪q x,gradient φ.1.toFun x⟫_ℝ ∂domainMeasure n Ω) = 0) :
    ∀ V : Wkp0SpaceOn n 1 2 Ω,
      Integrable (fun x => ⟪q x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
        (domainMeasure n Ω) ∧
      (∫ x,⟪q x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω) = 0 := by
  let Q : Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω) := hq.toLp q
  have hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] q := hq.coeFn_toLp
  have hPair (φ : TestFunctionOn n Ω) :
      ⟪Q,wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω)⟫_ℝ = 0 := by
    have hPhi : (wkpGradientCLM (testFunctionToH10 φ : WkpSpaceOn n 1 2 Ω) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
          gradient φ.1.toFun := wkpGradientCLM_testFunctionToWkp_ae φ
    rw [L2.inner_def]
    calc
      _ = ∫ x,⟪q x,gradient φ.1.toFun x⟫_ℝ ∂domainMeasure n Ω := by
        apply integral_congr_ae
        filter_upwards [hQ,hPhi] with x hx hy
        rw [hx,hy]
      _ = 0 := hcompact φ
  let G : Wkp0SpaceOn n 1 2 Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω) :=
    wkpGradientCLM.comp h10SubtypeL
  let L : Wkp0SpaceOn n 1 2 Ω →L[ℝ] ℝ := (innerSL ℝ Q).comp G
  have heq : (fun V : Wkp0SpaceOn n 1 2 Ω => L V) = fun _ => 0 :=
    (denseRange_testFunctionToH10Linear (n := n) (Ω := Ω)).equalizer
      L.continuous continuous_const (funext fun φ => by
        simpa only [L,G,ContinuousLinearMap.comp_apply,innerSL_apply_apply,h10SubtypeL_apply,
          Function.comp_apply,testFunctionToH10Linear_coe_apply,testFunctionToH1Linear_apply,
          testFunctionToH10_coe] using hPair φ)
  intro V
  have hV := congrFun heq V
  change ⟪Q,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω)⟫_ℝ = 0 at hV
  have hDensity : (fun x => ⟪Q x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ⟪q x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
    filter_upwards [hQ] with x hx
    rw [hx]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) Q (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω))).congr hDensity,?_⟩
  rw [← integral_congr_ae hDensity,← L2.inner_def,hV]

end WeightedCalderon.CriticalRegularity
