module

public import Proof.CalderonN.GreenWeak
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual row/source integrability from a bare GreenGerm.
True symmetry transports the given column L1 property, including
the trivial diagonal. Compact continuous source multiplication and
actual zero source germs give genuine global Bochner integrability.
No joint crossing-pole Fubini, positivity or inverse certificate.
Author: Codex AI; pinned Mathlib Apache-2.0
and BSD-3-Clause OpenAICalderon GreenGerm attribution retained. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter MeasureTheory
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "Y" => CalderonN.X n

theorem greenGerm_row_locallyIntegrableOn
    {Ω : Set Y} (hΩ : IsOpen Ω) {g : CalderonN.MetricField n}
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    {x : Y} (hx : x ∈ Ω) :
    LocallyIntegrableOn (fun y => G (x,y)) Ω := by
  have heq : (fun y => G (y,x)) =ᵐ[(volume : Measure Y).restrict Ω]
      (fun y => G (x,y)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    by_cases he : y = x
    · subst y
      rfl
    · exact hG.2.1 (y,x) ⟨hy,hx,he⟩
  exact LocallyIntegrableOn.congr heq (hG.2.2 x hx).1

theorem greenGerm_integrable_compact_source
    {Ω : Set Y} (hΩ : IsOpen Ω) {g : CalderonN.MetricField n}
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (f : Y → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) {x : Y} (hx : x ∈ Ω) :
    Integrable (fun y => G (x,y) * f y) := by
  have hrow := greenGerm_row_locallyIntegrableOn hΩ hG hx
  have hrowK := hrow.integrableOn_compact_subset hs hfc
  have hprod := hrowK.mul_continuousOn hf.continuousOn hfc
  apply ((integrable_indicator_iff (isClosed_tsupport f).measurableSet).2 hprod).congr
  filter_upwards with y
  by_cases hy : y ∈ tsupport f
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy,image_eq_zero_of_notMem_tsupport hy,mul_zero]

theorem compact_source_integral_eq_full
    (G : Y × Y → ℝ) (f : Y → ℝ) (K : Set Y)
    (hs : tsupport f ⊆ K) (x : Y) :
    (∫ y in K, G (x,y) * f y) = ∫ y, G (x,y) * f y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)),mul_zero]

end WeightedCalderon.GreenSource
end
