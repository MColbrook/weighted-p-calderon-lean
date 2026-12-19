module

public import DoubleMollifierJet
public import MollifiedEllipticRecovery

/-!
# Actual H1 regularity of an L2 distributional elliptic solution

The equation is the actual formal-adjoint test identity for
−div(A grad u) = f + div F, with genuine compact C∞ tests and actual
L2 classes. Its second-order and differentiated-coefficient terms are
spelled out in adjointTest. No gradient of u, inverse operator or H1
regularity certificate is an input.

The proof tests with the genuine double-mollified L2 function, uses
actual self/skew adjointness of the standard mollifier and the proved
matrix Friedrichs estimate, then constructs the actual H1 graph by
weak compactness. Compact support of an L2 representative is suitable
for applying the theorem to a localized field χu. This fixed-coefficient
regularity statement does not assert uniform constants over an external
semiclassical parameter.

New author: Codex AI. The actual convolution,
weak derivative and compactness foundations are attributed in the imported
modules to PDEAtlas Team and Mathlib under Apache-2.0, with immutable pins.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

/-- The expanded formal-adjoint test density for div(A grad), as an
actual L2 class. The word [j,i] means ∂_j∂_i of the actual test. -/
def adjointTest (A : Fin n → Fin n → Coefficient n) (φ : GlobalTest n) : L2Row n :=
  ∑ i, ∑ j,
    (((A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1)) • testJetLp φ [j, i] +
      ((A i j : WkpAmbientOn n 1 ∞ univ) (singleDerivIndex n j)) • testJetLp φ [i])

/-- Literal formal-adjoint distributional equation for
−div(A grad u)=f+div F, evaluated against every actual compact C∞ test. -/
def IsL2DistributionalSolution
    (A : Fin n → Fin n → Coefficient n) (u f : L2Row n) (F : Fin n → L2Row n) : Prop :=
  ∀ φ : GlobalTest n, ⟪u, adjointTest A φ⟫_ℝ =
    -⟪f, testJetLp φ []⟫_ℝ + ∑ i, ⟪F i, testJetLp φ [i]⟫_ℝ

/-- The actual distributional equation supplies the exact mollified
energy pairing, by a genuine double-mollified compact smooth test. -/
theorem mollified_pairing_of_distributional
    {ε : ℝ} (hε : 0 < ε) (A : Fin n → Fin n → Coefficient n)
    (u f : L2Row n) (F : Fin n → L2Row n) (hdist : IsL2DistributionalSolution A u f F)
    {uRep : EuclideanSpace ℝ (Fin n) → ℝ} (huRep : MemLp uRep 2 volume)
    (hcompact : HasCompactSupport uRep)
    (huAE : (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] uRep) :
    (∑ i, ⟪flux (standardMollifier n) hε A u i,
      mollifierDerivativeRowCLM (standardMollifier n) hε i u⟫_ℝ) =
      ⟪mollifierRowCLM (standardMollifier n) hε f,
        mollifierRowCLM (standardMollifier n) hε u⟫_ℝ -
      ∑ i, ⟪mollifierRowCLM (standardMollifier n) hε (F i),
        mollifierDerivativeRowCLM (standardMollifier n) hε i u⟫_ℝ := by
  let μ := standardMollifier n
  let v : Fin n → L2Row n := fun i ↦ mollifierDerivativeRowCLM μ hε i u
  obtain ⟨φ, hb, hfirst, hsecond⟩ :=
    exists_double_mollifier_test μ hε u huRep hcompact huAE
  have hterm (i j : Fin n) :
      ⟪mollifierDerivativeRowCLM μ hε j
          (((A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1)) • u) -
        mollifierRowCLM μ hε
          (((A i j : WkpAmbientOn n 1 ∞ univ) (singleDerivIndex n j)) • u), v i⟫_ℝ =
      -⟪u, ((A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1)) •
          mollifierDerivativeRowCLM μ hε j (v i) +
        ((A i j : WkpAmbientOn n 1 ∞ univ) (singleDerivIndex n j)) •
          mollifierRowCLM μ hε (v i)⟫_ℝ := by
    have h := inner_mollified_transport_row hε (A i j) j u (v i)
    rw [inner_add_left, inner_neg_left] at h
    rw [inner_sub_left]
    linarith
  have htranspose : (∑ i, ⟪flux μ hε A u i, v i⟫_ℝ) = -⟪u, adjointTest A φ⟫_ℝ := by
    calc
      _ = ∑ i, ∑ j, -⟪u,
          ((A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1)) •
            mollifierDerivativeRowCLM μ hε j (v i) +
          ((A i j : WkpAmbientOn n 1 ∞ univ) (singleDerivIndex n j)) •
            mollifierRowCLM μ hε (v i)⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        unfold flux
        rw [sum_inner]
        exact Finset.sum_congr rfl (fun j _ ↦ hterm i j)
      _ = _ := by
        simp only [adjointTest, hfirst, hsecond, v, inner_sum, Finset.sum_neg_distrib]
  have heq := hdist φ
  simp only [hb, hfirst] at heq
  have hfPair : ⟪f, mollifierRowCLM μ hε (mollifierRowCLM μ hε u)⟫_ℝ =
      ⟪mollifierRowCLM μ hε f, mollifierRowCLM μ hε u⟫_ℝ :=
    (inner_standardMollifierRowCLM_left hε f (mollifierRowCLM μ hε u)).symm
  have hFi (i : Fin n) : ⟪F i, mollifierRowCLM μ hε (v i)⟫_ℝ =
      ⟪mollifierRowCLM μ hε (F i), v i⟫_ℝ :=
    (inner_standardMollifierRowCLM_left hε (F i) (v i)).symm
  rw [hfPair] at heq
  dsimp only [v] at hFi
  simp_rw [hFi] at heq
  change (∑ i, ⟪flux μ hε A u i, v i⟫_ℝ) = _
  rw [htranspose]
  linarith

/-- Actual compactly supported L2 distributional solutions of a uniformly
elliptic W1-infinity matrix equation acquire an actual H1 representative.
The forcing may include the divergence of arbitrary actual L2 rows. -/
theorem exists_H1_of_distributional_elliptic
    (A : Fin n → Fin n → Coefficient n) {c : ℝ} (hc : 0 < c)
    (hell : ∀ᵐ x ∂domainMeasure n univ, ∀ ξ : Fin n → ℝ,
      c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j,
        (A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1) x * ξ j * ξ i)
    (u f : L2Row n) (F : Fin n → L2Row n) (hdist : IsL2DistributionalSolution A u f F)
    {uRep : EuclideanSpace ℝ (Fin n) → ℝ} (huRep : MemLp uRep 2 volume)
    (hcompact : HasCompactSupport uRep)
    (huAE : (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] uRep) :
    ∃ U : H¹(ℝ^n), wkpCoordinateCLM (baseIndex n 1) U = u :=
  exists_H1_of_mollified_pairings (standardMollifier n) A hc hell u f F
    (fun ε hε ↦ mollified_pairing_of_distributional hε A u f F hdist huRep hcompact huAE)

end WeightedCalderon.Friedrichs
