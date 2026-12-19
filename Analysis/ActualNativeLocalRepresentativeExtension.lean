module
public import ActualNativeL2SourcesLocality
/-! A true local AE representative is extended to a global representative
of the SAME actual native Lp class by using that class outside the room.
No global regularity or equality of local PDEs is inferred. This permits
actual local Holder data in a global native weak equation. Mathlib measure
restriction/AE calculus reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal
set_option autoImplicit false

theorem exists_actual_native_global_representative_equal_to_local
    {n : ℕ} {p : ℝ≥0∞} {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    (F : DerivLp n p Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : (F : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n (Ω ∩ S)] f) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      (F : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] g ∧ EqOn g f S := by
  classical
  let g (x : EuclideanSpace ℝ (Fin n)) := if x∈S then f x else F x
  refine ⟨g,?_,?_⟩
  · have hCond := (ae_restrict_iff' (hΩ.inter hS)).mp hF
    filter_upwards [ae_restrict_of_ae hCond,ae_restrict_mem hΩ] with x hx hxΩ
    by_cases hxS : x∈S
    · exact (hx ⟨hxΩ,hxS⟩).trans (by simp only [g,if_pos hxS])
    · simp only [g,if_neg hxS]
  · intro x hx
    exact if_pos hx

end WeightedCalderon.CriticalRegularity
