module

public import DoubleMollifierTest

/-!
# Actual second jets of a double-mollified L2 test

Two actual mollifications of a compactly supported L2 input yield a
genuine smooth compact test with the precise first and second L2 jets
needed to test a formal-adjoint elliptic equation. The original input
has no assumed weak derivative. New author: Codex AI agent
Codex AI. The proved convolution and weak-derivative
identifications reuse the pinned PDEAtlas and Mathlib foundations.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev Convolution
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

/-- A genuine compact smooth test realizes Jε²u, JεDε_i u and
Dε_jDε_i u exactly as actual L2 classes. -/
theorem exists_double_mollifier_test
    (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε) (u : L2Row n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume)
    (hfc : HasCompactSupport f)
    (huf : (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] f) :
    ∃ φ : GlobalTest n,
      testJetLp φ [] = mollifierRowCLM μ hε (mollifierRowCLM μ hε u) ∧
      (∀ i : Fin n, testJetLp φ [i] =
        mollifierRowCLM μ hε (mollifierDerivativeRowCLM μ hε i u)) ∧
      ∀ i j : Fin n, testJetLp φ [j, i] =
        mollifierDerivativeRowCLM μ hε j (mollifierDerivativeRowCLM μ hε i u) := by
  obtain ⟨φ₁, hb₁, _⟩ := exists_mollifier_test μ hε u hf hfc huf
  have hφ₁ : MemLp φ₁.1.toFun 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    φ₁.1.continuous.memLp_of_hasCompactSupport φ₁.1.hasCompactSupport
  have hJu : (mollifierRowCLM μ hε u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n univ] φ₁.1.toFun := by
    rw [← hb₁]
    exact testJetLp_ae φ₁ []
  obtain ⟨φ₂, hb₂, hd₂⟩ := exists_mollifier_test μ hε (mollifierRowCLM μ hε u)
    hφ₁ φ₁.1.hasCompactSupport hJu
  have hFirst (i : Fin n) : testJetLp φ₂ [i] =
      mollifierRowCLM μ hε (mollifierDerivativeRowCLM μ hε i u) := by
    refine (hd₂ i).trans ?_
    simpa only [mollifierH1CLM_base, mollifierH1CLM_derivative] using
      mollifierDerivativeRowCLM_base μ hε i (mollifierH1CLM μ hε u)
  refine ⟨φ₂, hb₂, hFirst, ?_⟩
  intro i j
  let W := mollifierH1CLM μ hε (mollifierDerivativeRowCLM μ hε i u)
  have hBase : baseRepresentative W =ᵐ[domainMeasure n univ]
      PDE.partialDeriv i φ₂.1.toFun := by
    change (wkpCoordinateCLM (baseIndex n 1) W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
    rw [mollifierH1CLM_base, ← hFirst i]
    exact testJetLp_ae φ₂ [i]
  have hSmooth : ContDiffOn ℝ 1 (PDE.partialDeriv i φ₂.1.toFun) univ := by
    simpa only [PDE.iteratedPartialDeriv] using
      ((PDE.contDiff_top_iteratedPartialDeriv (f := φ₂.1.toFun) φ₂.1.contDiff [i]).of_le (by simp)).contDiffOn
  have hd := wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn isOpen_univ W hSmooth hBase j
  rw [mollifierH1CLM_derivative] at hd
  apply Lp.ext
  exact (testJetLp_ae φ₂ [j, i]).trans hd.symm

end WeightedCalderon.Friedrichs
