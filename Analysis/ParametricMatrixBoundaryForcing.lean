module
public import UniformParametricClassicalResidual
public import MatrixBoundaryDirichletState
public import Proof.CalderonN.JointCoefficientSmoothness
public import Proof.CalderonN.CutoffCommutator

/-! Genuine parametric boundary trials and their actual negative-divergence
loads. A jointly smooth scalar with one common compact support defines actual
global test functions. The existing physical matrix boundary load is identified
with the literal operator, and its true joint smoothness and common support are
proved. No residual family or smoothness certificate is supplied.
Codex AI. Reuses attributed actual matrix-load proofs
and OpenAICalderon joint coefficient calculus at pinned 606ebcb3305a1780744151f8455e6ab81243e8fc
(BSD-3-Clause, Copyright 2026 Catalin I. Carstea and Lauri Oksanen). -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def compactParametricBoundaryTest
    (τ : P × Space n → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (K : Set (Space n)) (hK : IsCompact K)
    (hSupp : ∀ t x,x∉K → τ (t,x)=0) (t : P) :
    𝓓((⊤ : Opens (Space n)),ℝ) :=
  ⟨(fun x => τ (t,x)),hτ.comp (contDiff_const.prodMk contDiff_id),
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra h; exact hx (hSupp t x h)) hK.isClosed),subset_univ _⟩

theorem matrixBoundaryForcing_eq_negativeLop
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (x : Space n) :
    matrixBoundaryForcing G hG φ x =
      -(CalderonN.Elliptic.Lop (fun i j x => G x i j) φ.toFun x) := by
  rw [matrixBoundaryForcing_apply]
  rfl

theorem compactParametricBoundaryForcing_joint_smooth
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (τ : P × Space n → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (K : Set (Space n)) (hK : IsCompact K)
    (hSupp : ∀ t x,x∉K → τ (t,x)=0) :
    ContDiff ℝ ∞ (fun z : P × Space n =>
      matrixBoundaryForcing G hG (compactParametricBoundaryTest τ hτ K hK hSupp z.1) z.2) := by
  have ha : ∀ i j, CalderonN.Elliptic.Strict.JointSmooth
      (fun _ : P => fun x => G x i j) :=
    fun i j => (contDiffOn_univ.mp (hG.1 i j)).comp contDiff_snd
  have H := (CalderonN.Elliptic.Strict.jointSmooth_Lop (f := fun t x => τ (t,x)) ha hτ).neg
  convert H using 1
  funext z
  exact matrixBoundaryForcing_eq_negativeLop G hG _ z.2

theorem compactParametricBoundaryForcing_support
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (τ : P × Space n → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (K : Set (Space n)) (hK : IsCompact K)
    (hSupp : ∀ t x,x∉K → τ (t,x)=0) :
    ∀ t x,x∉K →
      matrixBoundaryForcing G hG (compactParametricBoundaryTest τ hτ K hK hSupp t) x=0 := by
  intro t x hx
  have hts : tsupport (fun y => τ (t,y)) ⊆ K :=
    closure_minimal (fun y hy => by by_contra h; exact hy (hSupp t y h)) hK.isClosed
  rw [matrixBoundaryForcing_eq_negativeLop]
  exact neg_eq_zero.mpr (CalderonN.Elliptic.CutoffCommutator.Lop_eq_zero_of_not_mem_tsupport
    (fun i j y => G y i j) (fun h => hx (hts h)))

end WeightedCalderon.DistributionRegularity
