module

public import UniformH2Scale
public import PDE.Spaces.Sobolev.GraphSpace.Norms
public import PDE.Analysis.Normed.PiLp.CompareExp

/-! A genuine common full H2 norm estimate. The actual representative comes
from the proved quantitative H2 energy/weak-compactness construction. Low
coordinates are controlled by actual Sobolev restriction, every second
coordinate by the explicit common budget, and the full finite-product norm
by the sum of its actual coordinate norms. Source localization/scaling and
higher-order induction remain separate obligations.
Author: Codex AI. Analytic foundations:
PDEAtlas Team and Mathlib, Apache-2.0, immutable pins in port manifests. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

def uniformH2FullConstant (n : ℕ) (K L Q P alpha : ℝ) : ℝ :=
  1 + (Fintype.card (DerivIndex n 2) : ℝ) *
    (1 + uniformH2NormConstant n K L Q P alpha (uniformH2Absorption alpha Q))

theorem uniformH2FullConstant_pos (K L Q P alpha : ℝ) :
    0 < uniformH2FullConstant n K L Q P alpha := by
  unfold uniformH2FullConstant uniformH2NormConstant
  positivity

theorem exists_zeroTrace_local_h2_uniform_norm
    (hΩopen : IsOpen Ω) (A : Fin n → Fin n → DerivLp n ∞ univ)
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Fin n → Fin n → NNReal) (ha : ∀ i j, LipschitzWith (C i j) (a i j))
    (hrep : ∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] a i j)
    {alpha : ℝ} (halpha : 0 < alpha) (hA : AEUniformlyElliptic A alpha)
    (f : DerivLp n 2 Ω) (u : H¹₀(Ω))
    (hu : PDE.Analysis.Variational.IsWeakSolution
      (variableCoeffForm (n := n) (Ω := Ω)
        (multiplicationCoefficientOperator (n := n) (Ω := Ω)
          (fun i j ↦ restrictDerivLp (n := n) (p := ∞) (subset_univ Ω) (A i j))))
      (loadFunctional (n := n) (Ω := Ω) f) u)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hηΩ : tsupport η.toFun ⊆ Ω)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : MeasurableSet V) (hηone : ∀ x ∈ V, η.toFun x = 1)
    (K L Q P : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖A i j‖ ≤ K) (hCL : ∀ i j, (C i j : ℝ) ≤ L)
    (hηQ : ‖testFunctionLpTop (n := n) (Ω := univ) η‖ ≤ Q)
    (hdηP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖ ≤ P) :
    ∃ W : WkpSpaceOn n 2 2 V,
      baseRepresentative W =ᵐ[domainMeasure n V]
        baseRepresentative (ZeroTrace.zeroExtendH10 hΩopen.measurableSet u) ∧
      (∀ i, ((W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by norm_num) i) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          (zeroExtendedGradient hΩopen.measurableSet u i : EuclideanSpace ℝ (Fin n) → ℝ)) ∧
      ‖W‖ ≤ uniformH2FullConstant n K L Q P alpha * (‖f‖ + ‖u‖) := by
  obtain ⟨W, hb, hd, hn⟩ := exists_zeroTrace_local_h2_with_uniform_budgets hΩopen A a C ha hrep
    halpha hA f u hu η hηΩ V hV hηone K L Q P hK hL hQ hP hAK hCL hηQ hdηP
  let C₁ := uniformH2NormConstant n K L Q P alpha (uniformH2Absorption alpha Q)
  let S := ‖f‖ + ‖u‖
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC₁ : 0 < C₁ := uniformH2NormConstant_pos K L Q P alpha (uniformH2Absorption alpha Q)
  have hg : 0 < uniformH2Absorption alpha Q := by unfold uniformH2Absorption; positivity
  let U₀ := ZeroTrace.zeroExtendH10 hΩopen.measurableSet u
  have hbaseEq : (W : WkpAmbientOn n 2 2 V) (baseIndex n 2) =
      restrictDerivLp (subset_univ V) (wkpCoordinateCLM (baseIndex n 1) U₀) := by
    apply Lp.ext
    exact hb.trans (restrictDerivLp_apply_ae (subset_univ V)
      (wkpCoordinateCLM (baseIndex n 1) U₀)).symm
  have hbase : ‖(W : WkpAmbientOn n 2 2 V) (baseIndex n 2)‖ ≤ ‖u‖ := by
    rw [hbaseEq]
    exact (norm_restrictDerivLp_le (subset_univ V) _).trans
      ((wkpCoordinateCLM_norm_le (baseIndex n 1) U₀).trans_eq
        (ZeroTrace.norm_zeroExtendH10 hΩopen.measurableSet u))
  have hfirst (i : Fin n) :
      ‖(W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by norm_num) i)‖ ≤ ‖u‖ := by
    have heq : (W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by norm_num) i) =
        restrictDerivLp (subset_univ V) (wkpCoordinateCLM (singleDerivIndex n i) U₀) := by
      apply Lp.ext
      exact (hd i).trans (restrictDerivLp_apply_ae (subset_univ V)
        (wkpCoordinateCLM (singleDerivIndex n i) U₀)).symm
    rw [heq]
    exact (norm_restrictDerivLp_le (subset_univ V) _).trans
      ((wkpCoordinateCLM_norm_le (singleDerivIndex n i) U₀).trans_eq
        (ZeroTrace.norm_zeroExtendH10 hΩopen.measurableSet u))
  have hlow : ‖u‖ ≤ (1 + C₁) * S := by
    have huS : ‖u‖ ≤ S := le_add_of_nonneg_left (norm_nonneg f)
    exact huS.trans (le_mul_of_one_le_left hS (by linarith))
  have hcoord (d : DerivIndex n 2) : ‖(W : WkpAmbientOn n 2 2 V) d‖ ≤ (1 + C₁) * S := by
    refine DerivIndex.inductionOnOrderTwo (fun d ↦ ‖(W : WkpAmbientOn n 2 2 V) d‖ ≤ (1 + C₁) * S)
      (hbase.trans hlow) (fun i ↦ (hfirst i).trans hlow) ?_ d
    intro d i k hdk
    have h := (hn d i k hdk).trans (sqrt_uniformH2Budget_le_linear (n := n) K L Q P ‖f‖ alpha
      (uniformH2Absorption alpha Q) ‖u‖ hK hL hQ hP (norm_nonneg _) halpha hg (norm_nonneg _))
    exact h.trans (by change C₁ * S ≤ (1 + C₁) * S; nlinarith)
  refine ⟨W, hb, hd, ?_⟩
  calc
    ‖W‖ ≤ ∑ d, ‖(W : WkpAmbientOn n 2 2 V) d‖ := PiLp.norm_le_sum_norm (W : WkpAmbientOn n 2 2 V)
    _ ≤ ∑ _d : DerivIndex n 2, (1 + C₁) * S := Finset.sum_le_sum (fun d _ ↦ hcoord d)
    _ = (Fintype.card (DerivIndex n 2) : ℝ) * ((1 + C₁) * S) := by simp
    _ ≤ uniformH2FullConstant n K L Q P alpha * (‖f‖ + ‖u‖) := by
      dsimp only [uniformH2FullConstant, C₁, S]
      nlinarith [add_nonneg (norm_nonneg f) (norm_nonneg u)]

end WeightedCalderon.Friedrichs
