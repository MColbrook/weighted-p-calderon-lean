module
public import MatrixSmoothSourcePointValue
public import SmoothMatrixTests
public import DJTestSecondOrder
public import ShrinkingNegativeIdentityJets
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Genuine shrinking compact quadratic tests for ANY actual globally
smooth SPD matrix. Their literal native negative-divergence sources have
one fixed positive value trace(C(q)), one common compact support and one
uniform bound, and vanish eventually at every point except q.
Codex AI; adapts the accepted ShrinkingDJTests
construction using its genuinely generic second-order matrix lemmas.
The compact jet and quadratic scaling proofs retain OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc, Carstea/Oksanen BSD-3-Clause
attribution; native test calculus and Mathlib limits are kernel checked. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace Metric
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_shrinking_uniform_matrix_tests
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (q : Space (m+1)) (hq : q∈D.carrier) :
    ∃ (φ : ℕ → SmoothTest D.carrier) (κ B : ℝ) (K : Set (Space (m+1))),
      κ=(∑ i : Fin (m+1),C q i i) ∧ 0 < κ ∧ 0 ≤ B ∧
      IsCompact K ∧ K⊆D.carrier ∧
      (∀ k : ℕ,(φ k) q=0 ∧
        matrixTestOperator (fun i j x => C x i j)
          (fun i j => contDiffOn_univ.mp (hC.1 i j)) D.carrier (φ k) q=κ ∧
        tsupport (matrixTestOperator (fun i j x => C x i j)
          (fun i j => contDiffOn_univ.mp (hC.1 i j)) D.carrier (φ k) :
            Space (m+1) → ℝ)⊆K ∧
        ∀ x,|matrixTestOperator (fun i j x => C x i j)
          (fun i j => contDiffOn_univ.mp (hC.1 i j)) D.carrier (φ k) x| ≤ B) ∧
      ∀ x≠q,∀ᶠ k : ℕ in atTop,
        matrixTestOperator (fun i j x => C x i j)
          (fun i j => contDiffOn_univ.mp (hC.1 i j)) D.carrier (φ k) x=0 := by
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp (D.carrier.isOpen.mem_nhds hq)
  let ρ : ℝ := min (R/2) 1
  have hρ : 0 < ρ := lt_min (by positivity) zero_lt_one
  have hρR : ρ < R := (min_le_left _ _).trans_lt (by linarith)
  let r (k : ℕ) : ℝ := ρ*(1/((k : ℝ)+1))
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrρ (k : ℕ) : r k ≤ ρ := by
    have hN : 1 ≤ (k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_le_of_le_one_right hρ.le ((div_le_one (by positivity)).mpr hN)
  have hr1 (k : ℕ) : r k ≤ 1 := (hrρ k).trans (min_le_right _ _)
  have hrad : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_const_nhds (x := ρ)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let K : Set (Space (m+1)) := closedBall q ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKD : K⊆D.carrier := (closedBall_subset_ball hρR).trans hBall
  obtain ⟨f,hf,hfc,hfs,_hf0,hjet⟩ :=
    exists_compact_negative_identity_jet (n := m+1)
  obtain ⟨B0,hB0,hJetBound⟩ := CalderonPatch.GreenPole.scaledTest_uniform_jets hf hfc
  have hs (k : ℕ) :
      tsupport (CalderonPatch.GreenPole.scaledTest f q (r k))⊆closedBall q (r k) :=
    CalderonPatch.GreenPole.scaledTest_tsupport hfs q (hr k)
  have hsD (k : ℕ) :
      tsupport (CalderonPatch.GreenPole.scaledTest f q (r k))⊆D.carrier :=
    ((hs k).trans (closedBall_subset_closedBall (hrρ k))).trans hKD
  let φ (k : ℕ) : SmoothTest D.carrier :=
    ⟨CalderonPatch.GreenPole.scaledTest f q (r k),
      CalderonPatch.GreenPole.scaledTest_contDiff hf q (r k),
      (isCompact_closedBall q (r k)).of_isClosed_subset (isClosed_tsupport _) (hs k),
      hsD k⟩
  let a := fun i j x => C x i j
  have ha (i j : Fin (m+1)) : ContDiffOn ℝ ∞ (a i j)
      (D.carrier : Set (Space (m+1))) := (hC.1 i j).mono (subset_univ _)
  obtain ⟨B,hB,hBound⟩ := exists_matrixNegativeDivergence_bound_of_uniform_jets
    (D.carrier : Set (Space (m+1))) K D.carrier.isOpen hK hKD a ha B0 hB0
  let op := matrixTestOperator a
    (fun i j => contDiffOn_univ.mp (hC.1 i j)) D.carrier
  have hEq (k : ℕ) (x : Space (m+1)) :
      op (φ k) x=matrixNegativeDivergence a (φ k) x := rfl
  have hsourceSupport (k : ℕ) :
      tsupport (op (φ k) : Space (m+1) → ℝ)⊆closedBall q (r k) :=
    (matrix_negative_divergence_tsupport a (φ k)).trans (hs k)
  let κ : ℝ := ∑ i : Fin (m+1),C q i i
  have hκ : 0 < κ := Finset.sum_pos
    (fun i _ => (hC.2 q (mem_univ q)).diag_pos) Finset.univ_nonempty
  refine ⟨φ,κ,B,K,rfl,hκ,hB,hK,hKD,?_,?_⟩
  · intro k
    refine ⟨(hjet q (r k) (hr k)).1,?_,
      (hsourceSupport k).trans (closedBall_subset_closedBall (hrρ k)),?_⟩
    · change op (φ k) q=κ
      rw [hEq]
      exact matrixNegativeDivergence_of_negative_identity_jet
        (D.carrier : Set (Space (m+1))) D.carrier.isOpen a ha (φ k)
        (φ k).contDiff q hq (hjet q (r k) (hr k)).2.1
        (hjet q (r k) (hr k)).2.2
    · intro x
      change |op (φ k) x| ≤ B
      by_cases hx : x∈K
      · rw [hEq]
        exact hBound (φ k) (φ k).contDiff
          (hJetBound q (r k) (hr k) (hr1 k)) x hx
      · have hz : op (φ k) x=0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx ((closedBall_subset_closedBall (hrρ k)) (hsourceSupport k h)))
        rw [hz,abs_zero]
        exact hB
  · intro x hx
    filter_upwards [hrad.eventually (eventually_lt_nhds (dist_pos.mpr hx))] with k hk
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hk.not_ge (mem_closedBall.mp (hsourceSupport k h)))

end WeightedCalderon.PhysicalExterior
