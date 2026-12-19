module
public import ActualCompactNativeFiniteForcing
public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.ZeroBoundaryCutoff
/-! Genuine finite Sobolev STATE graph from a LOCAL actual scalar reading.
A true compact smooth cutoff supported inside that room gives the literal
compact Ck scalar. The actual native cutoff of the ORIGINAL H10 state has
the same base; pinned weak-derivative uniqueness identifies its ENTIRE H1
graph with the restriction of the constructed W(k,2) graph. Every higher
row is the actual classical derivative. No higher graph for the original
unknown, global scalar reading, PDE or regularity certificate is assumed.
Reuses PDEAtlas Team Apache-2.0 native cutoffs/graph uniqueness and the
reviewed actual finite compact scalar graph constructor. Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open PDE
open scoped ContDiff ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_finite_cutoff_state_graph_of_local_scalar
    {n k : ℕ} {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) (hk : 1 ≤ k)
    (U : H¹₀(Ω)) (S : Set (ℝ^n)) (θ : ℝ^n → ℝ) (hθ : ContDiff ℝ k θ)
    (hBase : ∀ᵐ x ∂domainMeasure n Ω,x∈S → baseCoordCLM U x=θ x)
    (χ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ))
    (hχS : tsupport χ.toFun ⊆ S) :
    ∃ W : W^{k,2}(Ω),
      lowerOrderCLM hk W=(cutoffH10 hΩ χ U : H¹(Ω)) ∧
      ContDiff ℝ k (fun x => χ.toFun x*θ x) ∧
      HasCompactSupport (fun x => χ.toFun x*θ x) ∧
      (∀ β : DerivIndex n k,
        (wkpCoordinateCLM β W : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
          fun x => iteratedPartialDeriv (n := n) β.toList
            (fun y => χ.toFun y*θ y) x) ∧
      (wkpBaseCoordinateCLM W : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => χ.toFun x*θ x := by
  have hφ : ContDiff ℝ k (fun x => χ.toFun x*θ x) :=
    (χ.contDiff.of_le (by simp)).mul hθ
  have hφc : HasCompactSupport (fun x => χ.toFun x*θ x) :=
    χ.hasCompactSupport.mul_right
  obtain ⟨W,hRead,hWBase⟩ :=
    exists_actual_compact_native_finite_forcing (Ω := Ω)
      (fun x => χ.toFun x*θ x) hφ hφc
  have hCutoffBase : (baseCoordCLM (cutoffH10 hΩ χ U) : ℝ^n → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => χ.toFun x*baseCoordCLM U x := by
    rw [baseCoordCLM_cutoffH10]
    have hmul := mulLpLeft_apply_ae
      (testFunctionLpTop (n := n) (Ω := Ω) χ) (baseCoordCLM U)
    filter_upwards [hmul,testFunctionLpTop_apply_ae (n := n) (Ω := Ω) χ]
      with x hx hχ
    simpa only [mulLpLeft_apply,hχ] using hx
  have hCutoffθ : (baseCoordCLM (cutoffH10 hΩ χ U) : ℝ^n → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => χ.toFun x*θ x := by
    filter_upwards [hCutoffBase,hBase] with x hcut hbase
    rw [hcut]
    by_cases hx : x∈S
    · rw [hbase hx]
    · have hz : χ.toFun x=0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => hx (hχS ht))
      rw [hz,zero_mul,zero_mul]
  have hLowerBase :
      (wkpBaseCoordinateCLM (lowerOrderCLM hk W) : ℝ^n → ℝ)
        =ᵐ[domainMeasure n Ω] fun x => χ.toFun x*θ x := by
    rw [wkpBaseCoordinateCLM_lowerOrderCLM]
    exact hWBase
  have hWhole : lowerOrderCLM hk W=(cutoffH10 hΩ χ U : H¹(Ω)) := by
    apply WkpSpaceOn.ext_of_base_ae hΩ
    exact hLowerBase.trans hCutoffθ.symm
  exact ⟨W,hWhole,hφ,hφc,hRead,hWBase⟩

end WeightedCalderon.CriticalRegularity
