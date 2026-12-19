module
public import production_contract_full.CompositionVocabulary
public import FullPaperSobolevSourceBridge
public import SourceQuadraticComposition
/-! Complete Lemma 3.4 for all concrete rough Sobolev jets and literal norms.
Existing full coefficient-localization, density and tame estimates are reused
with their source attribution. New Mathlib-only source surface: Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open MeasureTheory Set SobolevSpace.GraphSpace
open scoped ENNReal ContDiff Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

theorem mixedScalarWord_eq_native {n r : ℕ} (w : List (Fin n ⊕ Fin r))
    (C : Space n × Space r → ℝ) :
    mixedScalarWord w C = WeightedCalderon.Nonlinear.coefficientWord w C := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change mixedScalarPartial i (mixedScalarWord w C) =
      WeightedCalderon.Nonlinear.coefficientPartial i
        (WeightedCalderon.Nonlinear.coefficientWord w C)
    rw [ih]
    rfl

theorem mixedVectorWord_eq_native {n r s : ℕ} (w : List (Fin n ⊕ Fin r))
    (C : Space n × Space r → Space s) :
    mixedVectorWord w C = WeightedCalderon.Nonlinear.vectorCoefficientWord w C := by
  funext x
  simp only [mixedVectorWord,WeightedCalderon.Nonlinear.vectorCoefficientWord,
    mixedScalarWord_eq_native]

theorem quadraticReaction_eq_native {n r s : ℕ}
    (C : Fin r → Fin r → Space n × Space r → Space s) :
    quadraticReaction C = WeightedCalderon.Nonlinear.vectorQuadraticReaction C := rfl

theorem vectorHkInfinityNorm_eq_native {n r k : ℕ} (U : VectorHk n r k univ) :
    essentialSupNorm (vectorHkBase U) =
      WeightedCalderon.Nonlinear.wholeVectorInfinityNorm (toNativeVectorHk U) :=
  toReal_eLpNorm

theorem nativeVectorBase_sub_ae {n r k : ℕ}
    (U V : WeightedCalderon.Nonlinear.WholeVectorHs n r k) :
    WeightedCalderon.Nonlinear.wholeVectorBase (U-V) =ᵐ[volume]
      fun x => WeightedCalderon.Nonlinear.wholeVectorBase U x -
        WeightedCalderon.Nonlinear.wholeVectorBase V x := by
  have hc (i : Fin r) :
      (wkpBaseCoordinateCLM (U.ofLp i-V.ofLp i) : Space n → ℝ) =ᵐ[volume]
        fun x => wkpBaseCoordinateCLM (U.ofLp i) x -
          wkpBaseCoordinateCLM (V.ofLp i) x := by
    simpa only [map_sub,SobolevSpace.domainMeasure,Measure.restrict_univ,Pi.sub_apply] using!
      Lp.coeFn_sub (wkpBaseCoordinateCLM (U.ofLp i))
        (wkpBaseCoordinateCLM (V.ofLp i))
  filter_upwards [ae_all_iff.mpr hc] with x hx
  apply PiLp.ext
  intro i
  exact hx i

theorem vectorHkInfinityDifference_eq_native {n r k : ℕ} (U V : VectorHk n r k univ) :
    essentialSupNorm (fun x => vectorHkBase U x-vectorHkBase V x) =
      WeightedCalderon.Nonlinear.wholeVectorInfinityNorm
        (toNativeVectorHk U-toNativeVectorHk V) := by
  unfold essentialSupNorm WeightedCalderon.Nonlinear.wholeVectorInfinityNorm
  rw [← toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae (nativeVectorBase_sub_ae (toNativeVectorHk U)
    (toNativeVectorHk V)).symm

theorem quadratic_composition
    (n m : ℕ) (hn : 2 ≤ n) (hm : (n : ℝ) < 2*(m : ℝ))
    (δ A : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ (C : Fin n → Fin n → (Space n) × (Space n) → Space n)
      (hC : ∀ i j, ContDiffOn ℝ ∞ (C i j)
        {q | q.2 ∈ Metric.ball 0 (2*δ)}),
      (∀ i j, ∀ α β : JetIndex n (2*m+2),
        (jetIndexWord α).length+(jetIndexWord β).length ≤ 2*m+2 →
        ∀ q : (Space n) × (Space n), q.2 ∈ Metric.ball 0 (2*δ) →
          ‖mixedVectorWord ((jetIndexWord α).map Sum.inl ++ (jetIndexWord β).map Sum.inr)
            (C i j) q‖ ≤ A) →
      ∀ U V : VectorHk n n m univ,
        essentialSupNorm (vectorHkBase U)+essentialSupNorm (vectorHkBase V) ≤ δ →
      ∃ W : VectorHk n n m univ,
        vectorHkBase W =ᵐ[volume]
          (fun x => quadraticReaction C x (vectorHkBase U x) -
            quadraticReaction C x (vectorHkBase V x)) ∧
        vectorHkNorm W ≤ B *
          ((essentialSupNorm (vectorHkBase U)+essentialSupNorm (vectorHkBase V)) * vectorHkDistance U V +
            (vectorHkNorm U+vectorHkNorm V) * essentialSupNorm (fun x => vectorHkBase U x-vectorHkBase V x)) := by
  obtain ⟨B,hB,hBound⟩ :=
    WeightedCalderon.Nonlinear.source_quadratic_composition_multiindex_estimate
      n m hn hm δ A hδ hδ1
  refine ⟨B,hB,?_⟩
  intro C hC hDeriv U V hSmall
  obtain ⟨W,hW,hNorm⟩ := hBound C hC
    (by
      intro i j α β hα q hq
      simpa only [mixedVectorWord_eq_native,jetIndexWord,DerivIndex.toList] using! hDeriv i j α β hα q hq)
    (toNativeVectorHk U) (toNativeVectorHk V)
    (by simpa only [vectorHkInfinityNorm_eq_native] using hSmall)
  refine ⟨ofNativeVectorHk W,?_,?_⟩
  · simpa only [vectorHkBase_eq_native,toNative_ofNative_VectorHk,
      quadraticReaction_eq_native] using hW
  · simpa only [vectorHkNorm_eq_native,toNative_ofNative_VectorHk,
      vectorHkDistance_eq_native,vectorHkInfinityNorm_eq_native,
      vectorHkInfinityDifference_eq_native,WeightedCalderon.Nonlinear.euclideanQuadraticBudget] using hNorm

end PalomarPaper
