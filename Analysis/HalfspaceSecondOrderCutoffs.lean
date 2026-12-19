module

public import SecondOrderBallCutoffs

/-! The ACTUAL radial second-order cutoffs have zero normal derivative on a
flat hyperplane through their centre. The coordinate formula proves this
without an even-reflection PDE or a derivative trace assumption. A new
constructor retains all actual support/range/first/second budgets and
adds that property for every such coordinate hyperplane.
The preceding independently reviewed radial algorithm is reused verbatim,
with its genuine squared-radius formula exposed for the new clause.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

theorem quadraticTransitionCutoff_normal_zero_on_flat {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ) (k : Fin n)
    (hz : z k=0) (x : EuclideanSpace ℝ (Fin n)) (hx : x k=0) :
    PDE.partialDeriv k (quadraticTransitionCutoff z r s) x=0 := by
  rw [quadraticTransitionCutoff_partial,quadraticBallLevel_partial,hx,hz,sub_self,mul_zero,zero_mul]

theorem exists_ball_cutoffs_with_second_bounds_and_flat_normal_zero {n : ℕ} :
    ∃ D1 D2 : ℝ,0 < D1 ∧ 0 < D2 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r R : ℝ),0 < r → r < R →
      ∃ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ),
        tsupport η.toFun ⊆ ball z R ∧
        (∀ x ∈ closedBall z r,η.toFun x=1) ∧
        (∀ x,0 ≤ η.toFun x ∧ η.toFun x ≤ 1) ∧
        (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),|PDE.partialDeriv i η.toFun x| ≤ D1/(R-r)) ∧
        (∀ (i k : Fin n) (x : EuclideanSpace ℝ (Fin n)),
          |PDE.partialDeriv k (PDE.partialDeriv i η.toFun) x| ≤ D2/(R-r)^2) ∧
        (∀ k : Fin n,z k=0 → ∀ x : EuclideanSpace ℝ (Fin n),x k=0 →
          PDE.partialDeriv k η.toFun x=0) := by
  obtain ⟨B1,B2,hB1,hB2,hBounds⟩ := exists_smoothTransition_first_second_derivative_bounds
  let D1 : ℝ := 4*B1+1
  let D2 : ℝ := 8*B1+16*B2+1
  have hD1 : 0 < D1 := by dsimp [D1]; positivity
  have hD2 : 0 < D2 := by dsimp [D2]; positivity
  refine ⟨D1,D2,hD1,hD2,?_⟩
  intro z r R hr hrR
  let s : ℝ := (r+R)/2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hgap : 0 < R-r := sub_pos.mpr hrR
  have hGapEq : s-r=(R-r)/2 := by dsimp [s]; ring
  let g := quadraticTransitionCutoff z r s
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := quadraticTransitionCutoff_contDiff z r s
  have hsupp : tsupport g ⊆ closedBall z s := quadraticTransitionCutoff_tsupport z hr hrs
  have hcompact : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hsupp
  let η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ) := ⟨g,hg,hcompact,subset_univ _⟩
  refine ⟨η,hsupp.trans (closedBall_subset_ball hsR),quadraticTransitionCutoff_one z hr hrs,
    quadraticTransitionCutoff_bounds z r s,?_,?_,?_⟩
  · intro i x
    change |PDE.partialDeriv i (quadraticTransitionCutoff z r s) x| ≤ D1/(R-r)
    calc
      _ ≤ 2*B1/(s-r) := quadraticTransitionCutoff_partial_bound B1 hB1 (fun t => (hBounds t).1) z hr hrs i x
      _ = 4*B1/(R-r) := by rw [hGapEq]; field_simp [hgap.ne'] <;> ring
      _ ≤ D1/(R-r) := div_le_div_of_nonneg_right (by dsimp [D1]; linarith) hgap.le
  · intro i k x
    change |PDE.partialDeriv k (PDE.partialDeriv i (quadraticTransitionCutoff z r s)) x| ≤ D2/(R-r)^2
    calc
      _ ≤ (2*B1+4*B2)/(s-r)^2 :=
        quadraticTransitionCutoff_second_partial_bound B1 B2 hB1 hB2 hBounds z hr hrs i k x
      _ = (8*B1+16*B2)/(R-r)^2 := by rw [hGapEq]; field_simp [hgap.ne'] <;> ring
      _ ≤ D2/(R-r)^2 := div_le_div_of_nonneg_right (by dsimp [D2]; linarith) (sq_nonneg _)

  · intro k hz x hx
    change PDE.partialDeriv k (quadraticTransitionCutoff z r s) x=0
    exact quadraticTransitionCutoff_normal_zero_on_flat z r s k hz x hx

end WeightedCalderon.CriticalRegularity
