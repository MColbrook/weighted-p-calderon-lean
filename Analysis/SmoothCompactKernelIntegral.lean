module

public import Proof.CalderonN.FixedKernelIntegral
public import WeakProblem

/-! A genuinely smooth compactly carried kernel integral, at every
finite derivative order and hence C-infinity. This is the exact generic
parameter-integral theorem in the attributed OpenAI Calderon code; it
has no Green/native inverse or dimension-three premise. Restricting
actual Lebesgue volume to a compact carrier supplies the finite measure.
Reuse: Cârstea/Oksanen, BSD-3-Clause, immutable commit
606ebcb3305a1780744151f8455e6ab81243e8fc, FixedKernelIntegral.
New smooth-order/Euclidean measure assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped ENNReal Topology

 theorem compactly_carried_integral_contDiffOn
    {A P : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [MeasurableSpace A] [OpensMeasurableSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    (μ : Measure A) [IsFiniteMeasure μ]
    (K U : Set A) (V : Set P) (hK : IsCompact K) (hKU : K ⊆ U)
    (hU : IsOpen U) (hV : IsOpen V) (hμ : μ Kᶜ = 0)
    (f : A → P → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (U ×ˢ V)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ∫ x, f x z ∂μ) V := by
  apply contDiffOn_infty.mpr
  intro k
  exact CalderonN.contDiffOn_integral_on_compact hK hKU hU hV hμ k f (hf.of_le (by simp))

 theorem compact_volume_integral_contDiffOn {n : ℕ} {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    (K U : Set (Space n)) (V : Set P) (hK : IsCompact K) (hKU : K ⊆ U)
    (hU : IsOpen U) (hV : IsOpen V)
    (f : Space n → P → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (U ×ˢ V)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ∫ x in K, f x z) V := by
  letI : IsFiniteMeasure ((volume : Measure (Space n)).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  apply compactly_carried_integral_contDiffOn (volume.restrict K) K U V hK hKU hU hV ?_ f hf
  simp [Measure.restrict_apply,hK.measurableSet]

end WeightedCalderon.GreenSource
end
