module

public import PDEAtlasSobolev

/-!
# Identifying the actual zero-trace closure with the geometric-trace kernel model

Both Sobolev models use genuine compactly supported C∞ functions. The proof
below identifies their closures in both directions, using the actual function
and actual Euclidean gradient Lp convergence, including every real p>1.

Reused topology, finite-product Sobolev graph, and coordinate gradient proofs:
PDEAtlas Team, Apache-2.0, immutable commit
`5667695a5658fd715b2b0066e961f33fe056b258`, rechecked in Lean 4.35.0.
Author of the new bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev Distributions
open SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]

/-- Regard an actual test function supported inside Ω as the same global test
function in the geometric-trace library's supported test submodule. -/
def atlasTestOfSmooth (φ : SmoothTest Ω) :
    SobolevSpace.GraphSpace.TestFunctionOn n (Ω : Set (Space n)) :=
  ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩, φ.tsupport_subset⟩

/-- A geometric-trace test element represents the same actual function a.e. -/
theorem atlasTest_value_ae
    (φ : SobolevSpace.GraphSpace.TestFunctionOn n (Ω : Set (Space n))) :
    (wkpCoordinateCLM (baseIndex n 1)
      (testFunctionToWkp (k := 1) (p := ENNReal.ofReal p) φ) : Space n → ℝ)
      =ᵐ[domainMeasure Ω] φ.1.toFun := by
  filter_upwards [testFunctionToWkp_coordinate_ae
    (k := 1) (p := ENNReal.ofReal p) φ (baseIndex n 1)] with x hx
  simpa only [wkpCoordinateCLM_apply, baseIndex_toList, PDE.iteratedPartialDeriv] using hx

/-- Its actual weak vector gradient is the actual classical Euclidean gradient
of the same test function. -/
theorem atlasTest_gradient_ae
    (φ : SobolevSpace.GraphSpace.TestFunctionOn n (Ω : Set (Space n))) :
    (wkpGradientCLM (testFunctionToWkp (k := 1) (p := ENNReal.ofReal p) φ) :
      Space n → Space n) =ᵐ[domainMeasure Ω] gradient φ.1.toFun := by
  have hrows : ∀ᵐ x ∂domainMeasure Ω, ∀ i : Fin n,
      ((testFunctionToWkp (k := 1) (p := ENNReal.ofReal p) φ :
        WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n)))
        (singleDerivIndex n i)) x = PDE.partialDeriv i φ.1.toFun x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [testFunctionToWkp_coordinate_ae
      (k := 1) (p := ENNReal.ofReal p) φ (singleDerivIndex n i)] with x hx
    simpa only [singleDerivIndex_toList, PDE.iteratedPartialDeriv] using hx
  filter_upwards [wkpGradientCLM_apply_ae
    (testFunctionToWkp (k := 1) (p := ENNReal.ofReal p) φ), hrows] with x hx hrow
  ext i
  exact (hx i).trans ((hrow i).trans (PDE.gradient_apply_eq_partialDeriv φ.1.toFun x i).symm)

/-- Coordinate extraction from the weak vector gradient is an actual bounded
linear operation on Lp; this identity fixes the representative issue. -/
theorem atlasCoordinate_eq_gradient_projection
    (U : WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) (i : Fin n) :
    wkpCoordinateCLM (singleDerivIndex n i) U =
      (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).compLpL
        (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) (wkpGradientCLM U) := by
  apply Lp.ext
  filter_upwards [wkpGradientCLM_apply_ae U,
    ContinuousLinearMap.coeFn_compLpL
      (EuclideanSpace.proj i : Space n →L[ℝ] ℝ) (wkpGradientCLM U)] with x hx hproj
  rw [hproj]
  change ((U : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n)))
    (singleDerivIndex n i)) x = (wkpGradientCLM U x) i
  exact (hx i).symm

/-- Convergence of actual function and actual Euclidean gradient implies
convergence in the geometric-trace library's first-order Sobolev norm. -/
theorem tendsto_atlasSobolev_of_value_gradient
    {U : ℕ → WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))}
    {V : WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))}
    (hvalue : Tendsto (fun k ↦ wkpCoordinateCLM (baseIndex n 1) (U k))
      atTop (𝓝 (wkpCoordinateCLM (baseIndex n 1) V)))
    (hgradient : Tendsto (fun k ↦ wkpGradientCLM (U k)) atTop (𝓝 (wkpGradientCLM V))) :
    Tendsto U atTop (𝓝 V) := by
  apply tendsto_wkp_of_coordinate_eLpNorm
  intro a
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hvalue
  · have hprojected := (((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).compLpL
        (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n)))).continuous.tendsto _).comp hgradient
    have hc : Tendsto (fun k ↦ wkpCoordinateCLM (singleDerivIndex n i) (U k))
        atTop (𝓝 (wkpCoordinateCLM (singleDerivIndex n i) V)) := by
      simpa only [atlasCoordinate_eq_gradient_projection, Function.comp_def] using hprojected
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hc

/-- The source's simultaneous smooth approximation is exactly membership in
the genuine W₀¹ᵖ closure used by the geometric trace theorem. Both directions
are proved, rather than identifying two different definitions by their names. -/
theorem hasZeroTrace_iff_atlasW0 {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) :
    HasZeroTrace Ω p u g ↔ hu.toAtlasSobolev ∈
      (wkp0SubmoduleOn (n := n) (k := 1) (p := ENNReal.ofReal p)
        (Ω := (Ω : Set (Space n)))).toSubmodule := by
  constructor
  · rintro ⟨φ, hφu, hφg⟩
    let ψ : ℕ → SobolevSpace.GraphSpace.TestFunctionOn n (Ω : Set (Space n)) :=
      fun k ↦ atlasTestOfSmooth (φ k)
    let T : ℕ → WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n)) :=
      fun k ↦ testFunctionToWkp (k := 1) (p := ENNReal.ofReal p) (ψ k)
    have hvalue : Tendsto (fun k ↦ wkpCoordinateCLM (baseIndex n 1) (T k))
        atTop (𝓝 (wkpCoordinateCLM (baseIndex n 1) hu.toAtlasSobolev)) := by
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
      have heq (k : ℕ) :
          eLpNorm ((wkpCoordinateCLM (baseIndex n 1) (T k) : Space n → ℝ) -
            (wkpCoordinateCLM (baseIndex n 1) hu.toAtlasSobolev : Space n → ℝ))
              (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) =
          eLpNorm (fun x ↦ φ k x - u x) (ENNReal.ofReal p) (domainMeasure Ω) := by
        apply eLpNorm_congr_ae
        filter_upwards [atlasTest_value_ae (p := p) (ψ k), hu.toAtlasSobolev_value_ae]
          with x hx hux
        simp only [Pi.sub_apply, T, hx, hux]
        rfl
      simpa only [heq] using hφu
    have hgradient : Tendsto (fun k ↦ wkpGradientCLM (T k))
        atTop (𝓝 (wkpGradientCLM hu.toAtlasSobolev)) := by
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
      have heq (k : ℕ) :
          eLpNorm ((wkpGradientCLM (T k) : Space n → Space n) -
            (wkpGradientCLM hu.toAtlasSobolev : Space n → Space n))
              (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) =
          eLpNorm (fun x ↦ gradient (φ k : Space n → ℝ) x - g x)
            (ENNReal.ofReal p) (domainMeasure Ω) := by
        apply eLpNorm_congr_ae
        filter_upwards [atlasTest_gradient_ae (p := p) (ψ k), hu.toAtlasSobolev_gradient_ae]
          with x hx hgx
        simp only [Pi.sub_apply, T, hx, hgx]
        rfl
      simpa only [heq] using hφg
    exact mem_Wkp0_of_tendsto_testFunctionToWkp hu.toAtlasSobolev ψ
      (tendsto_atlasSobolev_of_value_gradient hvalue hgradient)
  · intro hU
    have hclosure : hu.toAtlasSobolev ∈ closure
        (LinearMap.range (testFunctionToWkpLinear (n := n) (k := 1)
          (p := ENNReal.ofReal p) (Ω := (Ω : Set (Space n)))) :
          Set (WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n)))) := hU
    obtain ⟨X, hX, hXt⟩ := mem_closure_iff_seq_limit.mp hclosure
    choose ψ hψ using fun k ↦ (hX k : ∃ ψ, testFunctionToWkpLinear
      (n := n) (k := 1) (p := ENNReal.ofReal p) (Ω := (Ω : Set (Space n))) ψ = X k)
    have hT : Tendsto (fun k ↦ testFunctionToWkp (k := 1)
        (p := ENNReal.ofReal p) (ψ k)) atTop (𝓝 hu.toAtlasSobolev) := by
      have hlinear : Tendsto (fun k ↦ testFunctionToWkpLinear
          (n := n) (k := 1) (p := ENNReal.ofReal p) (Ω := (Ω : Set (Space n))) (ψ k))
          atTop (𝓝 hu.toAtlasSobolev) := by simpa only [hψ] using hXt
      simpa only [testFunctionToWkpLinear_apply] using hlinear
    let φ : ℕ → SmoothTest Ω := fun k ↦
      ⟨(ψ k).1.toFun, (ψ k).1.contDiff, (ψ k).1.hasCompactSupport, (ψ k).property⟩
    have hv := ((wkpCoordinateCLM (n := n) (m := 1) (p := ENNReal.ofReal p)
      (Ω := (Ω : Set (Space n))) (baseIndex n 1)).continuous.tendsto _).comp hT
    have hg := ((wkpGradientCLM (n := n) (p := ENNReal.ofReal p)
      (Ω := (Ω : Set (Space n)))).continuous.tendsto _).comp hT
    refine ⟨φ, ?_, ?_⟩
    · have heq (k : ℕ) :
          eLpNorm (fun x ↦ φ k x - u x) (ENNReal.ofReal p) (domainMeasure Ω) =
          eLpNorm ((wkpCoordinateCLM (baseIndex n 1)
            (testFunctionToWkp (k := 1) (p := ENNReal.ofReal p) (ψ k)) : Space n → ℝ) -
            (wkpCoordinateCLM (baseIndex n 1) hu.toAtlasSobolev : Space n → ℝ))
              (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) := by
        apply eLpNorm_congr_ae
        filter_upwards [atlasTest_value_ae (p := p) (ψ k), hu.toAtlasSobolev_value_ae]
          with x hx hux
        simp only [Pi.sub_apply, hx, hux]
        rfl
      simpa only [heq, Function.comp_apply, SobolevSpace.domainMeasure] using
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hv
    · have heq (k : ℕ) :
          eLpNorm (fun x ↦ gradient (φ k : Space n → ℝ) x - g x)
            (ENNReal.ofReal p) (domainMeasure Ω) =
          eLpNorm ((wkpGradientCLM
            (testFunctionToWkp (k := 1) (p := ENNReal.ofReal p) (ψ k)) : Space n → Space n) -
            (wkpGradientCLM hu.toAtlasSobolev : Space n → Space n))
              (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) := by
        apply eLpNorm_congr_ae
        filter_upwards [atlasTest_gradient_ae (p := p) (ψ k), hu.toAtlasSobolev_gradient_ae]
          with x hx hgx
        simp only [Pi.sub_apply, hx, hgx]
        rfl
      simpa only [heq, Function.comp_apply, SobolevSpace.domainMeasure] using
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hg

end WeightedCalderon.WeakProblem
