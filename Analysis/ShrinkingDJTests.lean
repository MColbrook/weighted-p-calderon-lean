module

public import DJTestSecondOrder
public import ShrinkingNegativeIdentityJets
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Genuine shrinking quadratic tests for the actual unshifted DJ
operator. The actual compact cutoff quadratic has zero value/first jet
and Hessian minus identity at the pole. Quadratic scaling preserves that
Hessian and keeps all derivatives through order two uniformly bounded.
The literal actual forcing has fixed positive value trace(DJ(q)), one
fixed compact support and one global pointwise bound, and is eventually
zero away from the pole. No Green/residual/point-law field is assumed.
The explicit radii and compact jets adapt the attributed OpenAICalderon
GreenPoleLaplacianTests proof at immutable606ebcb3305a1780744151f8455e6ab81243e8fc,
Cârstea/Oksanen, BSD-3-Clause; no metric/manifold or n>=3 restriction is
introduced. New bridge: Codex AI.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set Metric Matrix SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff Distributions Gradient

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem linearized_coefficient_trace_pos (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n) (q : Space n)
    (hγq : 0 < γ q) (haq : a q ≠ 0) :
    0 < ∑ i : Fin n, LinearizedLocal.coefficient p γ a i i q := by
  apply Finset.sum_pos
  · intro i _
    have he : (EuclideanSpace.single i (1 : ℝ) : Space n) ≠ 0 := by
      intro hz
      have hh := congrArg (fun z : Space n ↦ z i) hz
      simpa using hh
    have hh := fluxDerivative_positive p (γ q) hp hγq (a q) (EuclideanSpace.single i (1 : ℝ)) haq he
    simpa only [LinearizedLocal.coefficient,EuclideanSpace.inner_single_left,map_one,one_mul] using hh
  · exact Finset.univ_nonempty

 theorem exists_shrinking_uniform_DJ_tests
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0) (q : Space n) (hq : q ∈ Ω) (hγq : 0 < γ q) :
    ∃ (φ : ℕ → TestFunctionOn n Ω) (κ C : ℝ) (K : Set (Space n)),
      κ = (∑ i : Fin n, LinearizedLocal.coefficient p γ a i i q) ∧
      0 < κ ∧ 0 ≤ C ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ k : ℕ, (φ k).1.toFun q = 0 ∧
        uniformTestForcing Ω hΩ p γ a hγ ha hne (φ k) q = κ ∧
        tsupport (uniformTestForcing Ω hΩ p γ a hγ ha hne (φ k) : Space n → ℝ) ⊆ K ∧
        ∀ x : Space n, |uniformTestForcing Ω hΩ p γ a hγ ha hne (φ k) x| ≤ C) ∧
      ∀ x ≠ q, ∀ᶠ k : ℕ in atTop,
        uniformTestForcing Ω hΩ p γ a hγ ha hne (φ k) x = 0 := by
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hq)
  let ρ : ℝ := min (R/2) 1
  have hρ : 0 < ρ := lt_min (by positivity) zero_lt_one
  have hρR : ρ < R := (min_le_left _ _).trans_lt (by linarith)
  let r (k : ℕ) : ℝ := ρ * (1 / ((k : ℝ)+1))
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrρ (k : ℕ) : r k ≤ ρ := by
    have hN : 1 ≤ (k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_le_of_le_one_right hρ.le ((div_le_one (by positivity)).mpr hN)
  have hr1 (k : ℕ) : r k ≤ 1 := (hrρ k).trans (min_le_right _ _)
  have hrad : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_const_nhds (x := ρ)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let K : Set (Space n) := closedBall q ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ Ω := (closedBall_subset_ball hρR).trans hBall
  obtain ⟨f,hf,hfc,hfs,hf0,hjet⟩ := exists_compact_negative_identity_jet (n := n)
  obtain ⟨B,hB,hJetBound⟩ := CalderonPatch.GreenPole.scaledTest_uniform_jets hf hfc
  have hs (k : ℕ) : tsupport (CalderonPatch.GreenPole.scaledTest f q (r k)) ⊆ closedBall q (r k) :=
    CalderonPatch.GreenPole.scaledTest_tsupport hfs q (hr k)
  have hsΩ (k : ℕ) : tsupport (CalderonPatch.GreenPole.scaledTest f q (r k)) ⊆ Ω :=
    ((hs k).trans (closedBall_subset_closedBall (hrρ k))).trans hKΩ
  let φ (k : ℕ) : TestFunctionOn n Ω :=
    ⟨⟨CalderonPatch.GreenPole.scaledTest f q (r k),
      CalderonPatch.GreenPole.scaledTest_contDiff hf q (r k),
      (isCompact_closedBall q (r k)).of_isClosed_subset (isClosed_tsupport _) (hs k),
      subset_univ _⟩,hsΩ k⟩
  let A := LinearizedLocal.coefficient p γ a
  have hA (i j : Fin n) : ContDiffOn ℝ ∞ (A i j) Ω :=
    LinearizedLocal.coefficient_contDiffOn Ω hΩ p γ a hγ ha hne i j
  obtain ⟨C,hC,hBound⟩ := exists_matrixNegativeDivergence_bound_of_uniform_jets Ω K hΩ hK hKΩ A hA B hB
  let κ : ℝ := ∑ i : Fin n, A i i q
  have hκ : 0 < κ := linearized_coefficient_trace_pos p hp γ a q hγq (hne q hq)
  have hEq (k : ℕ) (x : Space n) : uniformTestForcing Ω hΩ p γ a hγ ha hne (φ k) x =
      matrixNegativeDivergence A (φ k).1.toFun x :=
    congrFun (uniformTestForcing_eq_matrixNegativeDivergence Ω hΩ p γ a hγ ha hne (φ k)) x
  have hsourceSupport (k : ℕ) :
      tsupport (uniformTestForcing Ω hΩ p γ a hγ ha hne (φ k) : Space n → ℝ) ⊆
        closedBall q (r k) :=
    (uniformTestForcing_tsupport_subset Ω hΩ p γ a hγ ha hne (φ k)).trans (hs k)
  refine ⟨φ,κ,C,K,rfl,hκ,hC,hK,hKΩ,?_,?_⟩
  · intro k
    refine ⟨(hjet q (r k) (hr k)).1,?_,(hsourceSupport k).trans (closedBall_subset_closedBall (hrρ k)),?_⟩
    · rw [hEq]
      exact matrixNegativeDivergence_of_negative_identity_jet Ω hΩ A hA (φ k).1.toFun
        (φ k).1.contDiff q hq (hjet q (r k) (hr k)).2.1 (hjet q (r k) (hr k)).2.2
    · intro x
      by_cases hx : x ∈ K
      · rw [hEq]
        exact hBound (φ k).1.toFun (φ k).1.contDiff (hJetBound q (r k) (hr k) (hr1 k)) x hx
      · have hz : uniformTestForcing Ω hΩ p γ a hγ ha hne (φ k) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h ↦ hx
            ((closedBall_subset_closedBall (hrρ k)) (hsourceSupport k h)))
        rw [hz,abs_zero]
        exact hC
  · intro x hx
    filter_upwards [hrad.eventually (eventually_lt_nhds (dist_pos.mpr hx))] with k hk
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hk.not_ge (mem_closedBall.mp (hsourceSupport k h)))

end WeightedCalderon.GreenSource
