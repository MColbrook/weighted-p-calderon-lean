module
public import Mathlib
/-! Explicit smooth positive, distinct one-dimensional weights with identical
inverse-power resistance. The native all-boundary-data DN construction is
separate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OneDimensional
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false

def actualLeftExponentialWeight (t : ℝ) : ℝ := Real.exp t

def actualRightExponentialWeight (t : ℝ) : ℝ := Real.exp (1-t)

theorem actual_reflected_exponential_resistance_eq (q : ℝ) :
    (∫ t in (0:ℝ)..1,(actualLeftExponentialWeight t)^q)=
      ∫ t in (0:ℝ)..1,(actualRightExponentialWeight t)^q := by
  simpa only [actualLeftExponentialWeight,actualRightExponentialWeight,
    sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
      (fun t : ℝ => (Real.exp t)^q) 1).symm

theorem exists_actual_distinct_equal_resistance_exponential_weights
    (p : ℝ) (_hp : 1<p) :
    ∃ gamma1 gamma2 : ℝ→ℝ,
      ContDiff ℝ ∞ gamma1 ∧ ContDiff ℝ ∞ gamma2 ∧
      (∀ t : ℝ,0<gamma1 t ∧ 0<gamma2 t) ∧
      (∀ t∈Icc (0:ℝ) 1,
        1≤gamma1 t ∧ gamma1 t≤Real.exp 1 ∧
          1≤gamma2 t ∧ gamma2 t≤Real.exp 1) ∧
      ((1/4:ℝ)∈Ioo (0:ℝ) 1) ∧ gamma1 (1/4)<gamma2 (1/4) ∧
      ¬EqOn gamma1 gamma2 (Ioo (0:ℝ) 1) ∧
      (∫ t in (0:ℝ)..1,(gamma1 t)^(-1/(p-1)))=
        ∫ t in (0:ℝ)..1,(gamma2 t)^(-1/(p-1)) := by
  have hstrict : actualLeftExponentialWeight (1/4)<actualRightExponentialWeight (1/4) := by
    exact Real.exp_lt_exp.mpr (by norm_num)
  refine ⟨actualLeftExponentialWeight,actualRightExponentialWeight,
    Real.contDiff_exp,Real.contDiff_exp.comp (contDiff_const.sub contDiff_id),
    (fun t => ⟨Real.exp_pos _,Real.exp_pos _⟩),?_,by norm_num,hstrict,?_,
    actual_reflected_exponential_resistance_eq (-1/(p-1))⟩
  · intro t ht
    refine ⟨Real.one_le_exp_iff.mpr ht.1,Real.exp_le_exp.mpr ht.2,
      Real.one_le_exp_iff.mpr (by linarith [ht.2]),
      Real.exp_le_exp.mpr (by linarith [ht.1])⟩
  · intro heq
    exact (ne_of_lt hstrict) (heq (by norm_num))

end WeightedCalderon.OneDimensional
end
