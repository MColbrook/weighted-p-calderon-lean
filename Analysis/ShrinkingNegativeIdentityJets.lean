module

public import WeakProblem
public import Proof.CalderonPatch.GreenPoleScaledJet

/-! A genuine compact cutoff quadratic with zero value/first jet and
negative identity Hessian, and its exact quadratic rescalings. The
construction adapts OpenAICalderon GreenPoleScaledJet.exists_compact_laplace_test
and reuses its proved compact-second-jet surjectivity/scaling. The actual
cutoff polynomial is constructed by the cited proof, not a prescribed-jet
axiom. No metric, manifold inverse or dimension>=3 hypothesis is used.
Attribution: Cârstea/Oksanen, BSD-3-Clause, immutable commit
606ebcb3305a1780744151f8455e6ab81243e8fc; pinned Mathlib calculus.
New bridge: Codex AI. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open Filter Matrix Set TopologicalSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions Topology

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem exists_compact_negative_identity_jet :
    ∃ φ : Space n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.closedBall 0 1 ∧ φ 0 = 0 ∧
      ∀ (q : Space n) (r : ℝ), 0 < r →
        CalderonPatch.GreenPole.scaledTest φ q r q = 0 ∧
        (∀ i : Fin n, CalderonN.coordDeriv i (CalderonPatch.GreenPole.scaledTest φ q r) q = 0) ∧
        CalderonN.hessian (CalderonPatch.GreenPole.scaledTest φ q r) q = -(1 : CalderonN.Mat n) := by
  let K : Compacts (Space n) := ⟨Metric.closedBall 0 1,isCompact_closedBall _ _⟩
  let J : CalderonPatch.ScalarSecondJet n := (0,0,⟨-(1 : CalderonN.Mat n),by change (-(1 : CalderonN.Mat n))ᵀ = -(1 : CalderonN.Mat n); simp⟩)
  obtain ⟨f,hf⟩ := CalderonPatch.surjective_compactSecondJet
    (K := K) (Metric.closedBall_mem_nhds _ (by norm_num)) J
  have hf0 : f 0 = 0 := congrArg Prod.fst hf
  refine ⟨f,f.contDiff,f.compact_supp,f.tsupport_subset,hf0,?_⟩
  intro q r hr
  let A := CalderonPatch.GreenPole.scaledTest (f : Space n → ℝ) q r
  have hA : ContDiff ℝ ∞ A := CalderonPatch.GreenPole.scaledTest_contDiff f.contDiff q r
  have hD (j : ℕ) : iteratedFDeriv ℝ j A q =
      (r ^ 2 * (r⁻¹)^j) • iteratedFDeriv ℝ j f (0 : Space n) := by
    rw [show A = CalderonPatch.GreenPole.scaledTest (f : Space n → ℝ) q r from rfl,
      CalderonPatch.GreenPole.scaledTest_iteratedFDeriv f.contDiff,sub_self,smul_zero]
  have hWord (j : ℕ) (u : Fin j → Fin n) :
      CalderonN.chartDerivativeWord (List.ofFn u) A q =
        (r^2 * (r⁻¹)^j) * CalderonN.chartDerivativeWord (List.ofFn u) f 0 := by
    rw [congrFun (CalderonN.chartDerivativeWord_ofFn j u hA) q,
      congrFun (CalderonN.chartDerivativeWord_ofFn j u f.contDiff) 0,hD]
    rfl
  have hFirst (i : Fin n) : CalderonN.coordDeriv i A q = 0 := by
    have hEq : CalderonN.coordDeriv i (f : Space n → ℝ) 0 = 0 :=
      congrArg (fun z : CalderonPatch.ScalarSecondJet n ↦ z.2.1 i) hf
    have hh := hWord 1 (fun _ ↦ i)
    simpa only [List.ofFn_succ,List.ofFn_zero,CalderonN.chartDerivativeWord,List.foldr_cons,
      List.foldr_nil,hEq,mul_zero] using hh
  have hSecond (i j : Fin n) : CalderonN.hessian A q i j = -(1 : CalderonN.Mat n) i j := by
    have hEq : CalderonN.hessian (f : Space n → ℝ) 0 i j = -(1 : CalderonN.Mat n) i j :=
      congrArg (fun z : CalderonPatch.ScalarSecondJet n ↦ z.2.2.val i j) hf
    have hR : r^2 * (r⁻¹)^2 = 1 := by rw [← mul_pow,mul_inv_cancel₀ hr.ne',one_pow]
    have hh : CalderonN.hessian A q i j = CalderonN.hessian (f : Space n → ℝ) 0 i j := by
      change CalderonN.coordDeriv i (CalderonN.coordDeriv j A) q =
        CalderonN.coordDeriv i (CalderonN.coordDeriv j (f : Space n → ℝ)) 0
      simpa only [List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
        Fin.succ_zero_eq_one,CalderonN.chartDerivativeWord,List.foldr_cons,List.foldr_nil,hR,one_mul]
        using hWord 2 ![i,j]
    exact hh.trans hEq
  refine ⟨?_,hFirst,Matrix.ext hSecond⟩
  simp [CalderonPatch.GreenPole.scaledTest,hf0]

end WeightedCalderon.GreenSource
