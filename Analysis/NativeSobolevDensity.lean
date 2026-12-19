module

public import NativeSobolevOperator
public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import PDE.Spaces.Sobolev.Localization.Cutoff.HigherOrderBounds

/-!
# Fixed-support smooth density passes the actual scaled elliptic estimate

Global smooth density is multiplied by one fixed compact cutoff. Thus all
approximants satisfy the same compact-test estimate with the same constant.
Closedness of the genuine scaled row-sum inequality passes it to the actual
Sobolev cutoff graph and its true bounded differential operator.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set Filter
open scoped ENNReal Sobolev Topology
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem continuous_scaledGraphSum (h : ℝ) (k : ℕ) :
    Continuous (scaledGraphSum (n := n) (k := k) (V := univ) h) := by
  change Continuous (fun U : WkpSpaceOn n k 2 univ ↦
    ∑ d : DerivIndex n k, h ^ d.toList.length * ‖wkpCoordinateCLM d U‖)
  exact continuous_finset_sum _ (fun d _ ↦ continuous_const.mul (wkpCoordinateCLM d).continuous.norm)

theorem denseRange_nativeCanonicalGraph (μ : Approximation.Mollifier n) (k : ℕ) :
    DenseRange (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ)) := by
  intro U
  obtain ⟨f, hf, hcs, ht⟩ := SobolevSpace.GraphSpace.globalApproximation_WkpSpace (n := n) (p := (2 : ENNReal)) μ (by norm_num : (2 : ENNReal) ≠ ∞) k U
  let φ : ℕ → NativeTest n := fun m ↦ ⟨f m, hf m, hcs m, by simp⟩
  have heq (m : ℕ) :
      globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) (φ m) =
        mkWkpSpaceOnOfContDiff (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) (f m) (hf m) (hcs m) := rfl
  have hseq : Tendsto (fun m ↦ globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) (φ m))
      atTop (𝓝 U) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [heq] using ht
  exact mem_closure_of_tendsto hseq (Eventually.of_forall fun m ↦ ⟨φ m, rfl⟩)

theorem nativeCanonicalGraph_base_ae (k : ℕ) (φ : NativeTest n) :
    baseRepresentative (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ)
      =ᵐ[domainMeasure n univ] φ.toFun := by
  simpa only [baseRepresentative, baseIndex_toList, PDE.iteratedPartialDeriv] using
    globalTestFunctionToWkpOn_coordinate_ae (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ (baseIndex n k)

theorem higherOrderCutoff_nativeCanonical (k : ℕ) (hk : 0 < k) (ψ φ : NativeTest n) :
    higherOrderCutoffCLM (n := n) (Ω := univ) hk isOpen_univ ψ
      (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ) =
        globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ)
          (coefficientMultiplierLinear ψ.toFun ψ.contDiff φ) := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  filter_upwards [higherOrderCutoffCLM_base_ae hk isOpen_univ ψ
    (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ),
    nativeCanonicalGraph_base_ae k φ,
    nativeCanonicalGraph_base_ae k (coefficientMultiplierLinear ψ.toFun ψ.contDiff φ)] with x hx hy hz
  change baseRepresentative (higherOrderCutoffCLM (n := n) (Ω := univ) hk isOpen_univ ψ
    (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ)) x =
      baseRepresentative (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ)
        (coefficientMultiplierLinear ψ.toFun ψ.contDiff φ)) x
  rw [hx, hy, hz]
  rfl

theorem scaled_cutoff_sobolev_estimate_of_test_estimate
    (μ : Approximation.Mollifier n) (h : ℝ) (k : ℕ)
    (P : WkpSpaceOn n (k + 2) 2 univ →L[ℝ] WkpSpaceOn n k 2 univ)
    (T : NativeTest n →ₗ[ℝ] NativeTest n)
    (hP : ∀ φ : NativeTest n,
      P (globalTestFunctionToWkpOn (n := n) (k := k + 2) (p := (2 : ENNReal)) (Ω := univ) φ) =
        globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) (T φ))
    (V : Set (EuclideanSpace ℝ (Fin n))) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ V)
    (C : ℝ)
    (hest : ∀ φ : NativeTest n, tsupport φ.toFun ⊆ V →
      scaledNativeTestSum h (k + 2) φ ≤ C *
        (scaledNativeTestSum h k (T φ) + ‖nativeTestJetLinear [] φ‖))
    (U : WkpSpaceOn n (k + 2) 2 univ) :
    scaledGraphSum h (higherOrderCutoffCLM (by omega : 0 < k + 2) isOpen_univ ψ U) ≤
      C * (scaledGraphSum h (P (higherOrderCutoffCLM (by omega : 0 < k + 2) isOpen_univ ψ U)) +
        ‖wkpBaseCoordinateCLM (higherOrderCutoffCLM (by omega : 0 < k + 2) isOpen_univ ψ U)‖) := by
  let M := higherOrderCutoffCLM (n := n) (Ω := univ) (by omega : 0 < k + 2) isOpen_univ ψ
  let S : Set (WkpSpaceOn n (k + 2) 2 univ) :=
    {W | scaledGraphSum h (M W) ≤ C * (scaledGraphSum h (P (M W)) + ‖wkpBaseCoordinateCLM (M W)‖)}
  have hclosed : IsClosed S := isClosed_le
    ((continuous_scaledGraphSum h (k + 2)).comp M.continuous)
    (continuous_const.mul (((continuous_scaledGraphSum h k).comp (P.continuous.comp M.continuous)).add
      ((wkpBaseCoordinateCLM.continuous.comp M.continuous).norm)))
  have hsub : Set.range (globalTestFunctionToWkpOn (n := n) (k := k + 2) (p := (2 : ENNReal)) (Ω := univ)) ⊆ S := by
    rintro W ⟨φ, rfl⟩
    change scaledGraphSum h (M _) ≤ _
    dsimp only [M]
    rw [higherOrderCutoff_nativeCanonical]
    rw [hP, nativeCanonicalGraph_base, ← scaledNativeTestSum_eq_scaledGraphSum,
      ← scaledNativeTestSum_eq_scaledGraphSum]
    apply hest
    have hs : tsupport (coefficientMultiplierLinear ψ.toFun ψ.contDiff φ).toFun ⊆ tsupport ψ.toFun := by
      change closure (Function.support (ψ.toFun * φ.toFun)) ⊆ closure (Function.support ψ.toFun)
      exact closure_mono (Function.support_mul_subset_left _ _)
    exact hs.trans hψ
  exact (closure_minimal hsub hclosed) (denseRange_nativeCanonicalGraph μ (k + 2) U)

end WeightedCalderon.Friedrichs
