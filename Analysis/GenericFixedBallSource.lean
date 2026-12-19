module

public import Mathlib
public import MetricFixedBallSource

/-! A genuinely bounded unshifted Dirichlet inverse for a general real,
uniformly elliptic matrix on the unit ball, in every positive dimension.
It is the actual Lax--Milgram inverse composed with the actual L2 load map;
no Green kernel, native inverse regularity or solution certificate is supplied.
AI-author Codex AI. Reuses pinned Tau Ceti energy/coercivity
and Lax--Milgram (Apache-2.0), via OpenAICalderon's selected release layout
(BSD-3-Clause/notices), and Mathlib Riesz/CLM calculus (Apache-2.0). -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace CalderonN

open MeasureTheory Set TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise

variable {n : ℕ}
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

abbrev GenericFixedBallL2 (n : ℕ) :=
  Lp ℝ 2 (Measure.restrict (volume : Measure (X n)) (fixedBallOpens n))

local notation "L2B" => GenericFixedBallL2 n

local instance genericSourceOperatorNormedAddCommGroup :
    NormedAddCommGroup (L2B →L[ℝ] FixedBallH1Zero n) := by
  convert! (ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := L2B)
    (F := FixedBallH1Zero n) (σ₁₂ := RingHom.id ℝ))


theorem fixedBallCoefficientMem {a : X n → Mat n} (ha : Continuous a) {lo hi : ℝ}
    (he : UniformlyEllipticOn (fixedBallOpens n : Set (X n)) a lo hi) :
    MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      ((volume : Measure (X n)).restrict (fixedBallOpens n)) :=
  memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) he.upper_nonneg ha.aestronglyMeasurable
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx eta xi => he.upper_bound hx eta xi)
    (by intro x hx; simp) (by intro x hx; simp)

theorem fixedBallMatrixForm_coercive (hn : 0 < n)
    {a : X n → Mat n} (ha : Continuous a) {lo hi : ℝ}
    (he : UniformlyEllipticOn (fixedBallOpens n : Set (X n)) a lo hi) :
    IsCoercive (energyFormH1L0 (fixedBallCoefficientMem ha he)) := by
  cases n with
  | zero => omega
  | succ k =>
    apply isCoercive_energyFormH1L0 (fixedBallCoefficientMem ha he)
      (energyFormH1_poincare_constant_pos he.pos (le_refl 0)
        (by norm_num : (0 : ℝ) ≤ 2) (by simpa using he.pos))
    intro w
    simpa only [mul_one,Submodule.norm_coe,Pi.zero_def] using
      he.mul_norm_sq_le_energyFormH1_self_of_subset_ball (b := (0 : X (k+1) → X (k+1))) (c := (0 : X (k+1) → ℝ)) (beta := 0) (gamma := 0) ha.aestronglyMeasurable
      aestronglyMeasurable_const aestronglyMeasurable_const
      (by intro x hx; simp) (by intro x hx; simp) (by intro x hx; simp)
      (show (fixedBallOpens (k+1) : Set (X (k+1))) ⊆ Metric.ball 0 (1:ℝ) from Subset.rfl)
      w.property

def genericFixedBallSource (hn : 0 < n)
    {a : X n → Mat n} (ha : Continuous a) {lo hi : ℝ}
    (he : UniformlyEllipticOn (fixedBallOpens n : Set (X n)) a lo hi) :
    L2B →L[ℝ] FixedBallH1Zero n :=
  ((fixedBallMatrixForm_coercive hn ha he).continuousLinearEquivOfBilin.symm :
      FixedBallH1Zero n →L[ℝ] FixedBallH1Zero n).comp
    (W1p0.valueL : FixedBallH1Zero n →L[ℝ] L2B).adjoint

theorem genericFixedBallSource_weak (hn : 0 < n)
    {a : X n → Mat n} (ha : Continuous a) {lo hi : ℝ}
    (he : UniformlyEllipticOn (fixedBallOpens n : Set (X n)) a lo hi) (F : L2B) :
    IsWeakSolutionDirichlet a 0 0 F (genericFixedBallSource hn ha he F) := by
  intro v
  simp only [Pi.zero_def]
  rw [← energyFormH1L0_apply (fixedBallCoefficientMem ha he)]
  change (energyFormH1L0 (fixedBallCoefficientMem ha he))
    ((fixedBallMatrixForm_coercive hn ha he).solutionOfInner
      ((W1p0.valueL : FixedBallH1Zero n →L[ℝ] L2B).adjoint F)) v = _
  rw [IsCoercive.apply_solutionOfInner_eq_inner,
    ContinuousLinearMap.adjoint_inner_left,dirichletForcing_apply,W1p0.valueL_apply]

theorem genericFixedBallSource_bound (hn : 0 < n)
    {a : X n → Mat n} (ha : Continuous a) {lo hi : ℝ}
    (he : UniformlyEllipticOn (fixedBallOpens n : Set (X n)) a lo hi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : L2B, ‖genericFixedBallSource hn ha he F‖ ≤ C * ‖F‖ :=
  ⟨‖genericFixedBallSource hn ha he‖,norm_nonneg _,
    (genericFixedBallSource hn ha he).le_opNorm⟩


end CalderonN
end
