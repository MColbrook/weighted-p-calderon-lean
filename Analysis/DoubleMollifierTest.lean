module

public import MatrixFriedrichs
public import PDE.Spaces.Sobolev.Calculus.Differentiation.Representative
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import PDE.Spaces.Sobolev.Approximation.Mollification.Congruence

/-!
# Genuine smooth tests for mollifying actual compactly supported L2 data

The smoothing is an actual convolution of an actual L2 representative.
Compact support and C∞ regularity are proved, and the actual L2 jets are
identified through uniqueness of weak derivatives. No H1 regularity of
the original input is assumed.

Reused convolution and weak-derivative proofs: PDEAtlas Team, Apache-2.0,
immutable pin 5667695a5658fd715b2b0066e961f33fe056b258, and pinned Mathlib.
New assembly author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev Convolution
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open PDE.Analysis

variable {n : ℕ}

abbrev GlobalTest (n : ℕ) := TestFunctionOn n univ

/-- Every jet of a genuine smooth compact test is an actual L2 row. -/
def testJetLp (φ : GlobalTest n) (word : List (Fin n)) : L2Row n :=
  toLpOfContCompact (PDE.iteratedPartialDeriv word φ.1.toFun)
    (PDE.contDiff_top_iteratedPartialDeriv φ.1.contDiff word).continuous
    (SobolevSpace.hasCompactSupport_iteratedPartialDeriv φ.1.hasCompactSupport word)

theorem testJetLp_ae (φ : GlobalTest n) (word : List (Fin n)) :
    (testJetLp φ word : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv word φ.1.toFun :=
  toLpOfContCompact_coeFn
    (PDE.contDiff_top_iteratedPartialDeriv φ.1.contDiff word).continuous
    (SobolevSpace.hasCompactSupport_iteratedPartialDeriv φ.1.hasCompactSupport word)

/-- The row-space convolution is the actual pointwise mollification of
its representative almost everywhere. -/
theorem mollifierRowCLM_ae_mollify
    (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε) (u : L2Row n) :
    (mollifierRowCLM μ hε u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      mollify μ ε (u : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hconv := convolutionL2CLM_ae_eq (scaled μ ε) (integrable_scaled μ hε)
    (wholeSpaceL2Equiv u)
  have hJ : (mollifierL2CLM μ hε (wholeSpaceL2Equiv u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] mollify μ ε (wholeSpaceL2Equiv u : EuclideanSpace ℝ (Fin n) → ℝ) := by
    simpa only [mollifierL2CLM, mollify] using hconv
  have hOut := (wholeSpaceL2Equiv_ae (mollifierRowCLM μ hε u)).symm
  rw [wholeSpaceL2Equiv_mollifierRowCLM] at hOut
  have hEq := mollify_congr_ae μ ε (wholeSpaceL2Equiv_ae u)
  have h := hOut.trans (hJ.trans (Eventually.of_forall (fun x ↦ congrFun hEq x)))
  simpa only [domainMeasure, Measure.restrict_univ] using h

theorem hasCompactSupport_mollify
    (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfc : HasCompactSupport f) : HasCompactSupport (mollify μ ε f) := by
  exact HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (scaled_hasCompactSupport μ hε) hfc

/-- A mollified compactly supported actual L2 input is represented by a
genuine C∞ compact test, with its exact base and first derivative L2 rows. -/
theorem exists_mollifier_test
    (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε) (u : L2Row n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume)
    (hfc : HasCompactSupport f)
    (huf : (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] f) :
    ∃ φ : GlobalTest n, testJetLp φ [] = mollifierRowCLM μ hε u ∧
      ∀ i : Fin n, testJetLp φ [i] = mollifierDerivativeRowCLM μ hε i u := by
  have hSmooth := mollify_contDiff_of_pos μ hε f (hf.locallyIntegrable (by norm_num))
  have hCompact := hasCompactSupport_mollify μ hε hfc
  let φ : GlobalTest n :=
    ⟨TestFunction.mk (mollify μ ε f) hSmooth hCompact (subset_univ _), subset_univ _⟩
  have hufVol : (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f := by
    simpa only [domainMeasure, Measure.restrict_univ] using huf
  have hCong := mollify_congr_ae μ ε hufVol
  have hRow : (mollifierRowCLM μ hε u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n univ] φ.1.toFun :=
    (mollifierRowCLM_ae_mollify μ hε u).trans
      (Eventually.of_forall (fun x ↦ congrFun hCong x))
  refine ⟨φ, ?_, ?_⟩
  · apply Lp.ext
    exact (testJetLp_ae φ []).trans hRow.symm
  · intro i
    let U := mollifierH1CLM μ hε u
    have hBase : baseRepresentative U =ᵐ[domainMeasure n univ] φ.1.toFun := by
      change (wkpCoordinateCLM (baseIndex n 1) U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
      rw [mollifierH1CLM_base]
      exact hRow
    have hDerivative := wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn
      isOpen_univ U (hSmooth.of_le (by simp)).contDiffOn hBase i
    rw [mollifierH1CLM_derivative] at hDerivative
    apply Lp.ext
    exact (testJetLp_ae φ [i]).trans hDerivative.symm

end WeightedCalderon.Friedrichs
