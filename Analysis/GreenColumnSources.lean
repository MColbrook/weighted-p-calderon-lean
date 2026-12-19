module

public import GreenGermSourceIntegrability
public import GreenCutoffSourceLocal

/-! Compact column sources for the literal Green law. Integrability is
derived from the defining column L1 property and compact support;
symmetry gives the actual row/column integral identification.
Codex AI; pinned Mathlib Apache-2.0 and
OpenAICalderon BSD-3-Clause GreenGerm attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter MeasureTheory
open CalderonN
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem greenGerm_integrable_compact_column_source
    {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : MetricField n}
    {G : X n × X n → ℝ} (hG : GreenGerm Ω g G)
    (f : X n → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) {x : X n} (hx : x ∈ Ω) :
    Integrable (fun y => G (y,x) * f y) := by
  have hcol := (hG.2.2 x hx).1
  have hcolK := hcol.integrableOn_compact_subset hs hfc
  have hprod := hcolK.mul_continuousOn hf.continuousOn hfc
  apply ((integrable_indicator_iff (isClosed_tsupport f).measurableSet).2 hprod).congr
  filter_upwards with y
  by_cases hy : y ∈ tsupport f
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy,image_eq_zero_of_notMem_tsupport hy,mul_zero]

theorem compact_column_integral_eq_full
    (G : X n × X n → ℝ) (f : X n → ℝ) (K : Set (X n))
    (hs : tsupport f ⊆ K) (x : X n) :
    (∫ y in K, G (y,x) * f y) = ∫ y, G (y,x) * f y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)),mul_zero]

theorem greenGerm_column_set_integral_eq_row
    {Ω : Set (X n)} {g : MetricField n} {G : X n × X n → ℝ}
    (hG : GreenGerm Ω g G) (f : X n → ℝ)
    (K : Set (X n)) (hs : tsupport f ⊆ K) (hKΩ : K ⊆ Ω)
    {x : X n} (hx : x ∈ Ω) :
    (∫ y in K, G (y,x) * f y) = ∫ y, G (x,y) * f y := by
  rw [compact_column_integral_eq_full G f K hs x]
  exact greenGerm_source_column_integral_eq_row hG f (hs.trans hKΩ) hx

end WeightedCalderon.GreenSource
end
