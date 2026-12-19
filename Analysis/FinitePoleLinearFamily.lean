module

public import SourceChartSecondJetRange
public import OpenPoleSecondJetSpan

/-! Actual finite linear combinations of literal scalar fields.
The actual second-jet map has exactly the span of the individual field jets.
This supplies genuine finite Green-pole families for the already proved smooth
coordinate/jet-transport theorems. No frame or derivative range is assumed.
Reuse: pinned BSD-3-Clause OpenAICalderon openChartSecondJet/sourceSecondJet
linearity, Mathlib finite sums and submodule range. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m k : ℕ}
local notation "Y" => CalderonN.X (m+1)

def finiteScalarFamily (f : Fin k → Y → ℝ) :
    (Fin k → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun c x := ∑ i, c i * f i x
  map_add' a b := by
    funext x
    change (∑ i, (a i+b i)*f i x) = (∑ i,a i*f i x)+(∑ i,b i*f i x)
    simp only [add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    funext x
    change (∑ i,(c*a i)*f i x) = c*(∑ i,a i*f i x)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc c (a i) (f i x)

theorem finiteScalarFamily_contDiffOn
    {U : Set Y} (f : Fin k → Y → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (c : Fin k → ℝ) :
    ContDiffOn ℝ ∞ (finiteScalarFamily f c) U := by
  change ContDiffOn ℝ ∞ (fun x => ∑ i,c i*f i x) U
  exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (hf i)

theorem sourceSecondJet_finiteScalarFamily
    {U : Set Y} (hU : IsOpen U) {x : Y} (hx : x ∈ U)
    (f : Fin k → Y → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (c : Fin k → ℝ) :
    CalderonPatch.sourceSecondJet hU hx (finiteScalarFamily f)
      (finiteScalarFamily_contDiffOn f hf) c =
      ∑ i,c i • CalderonPatch.smoothSecondJet hU hx (f i) (hf i) := by
  let fs : Fin k → CalderonPatch.openChartScalars U := fun i => ⟨f i,hf i⟩
  have he : (⟨finiteScalarFamily f c,finiteScalarFamily_contDiffOn f hf c⟩ :
      CalderonPatch.openChartScalars U) = ∑ i,c i • fs i := by
    apply Subtype.ext
    funext y
    simp [finiteScalarFamily,fs,Finset.sum_apply]
  rw [CalderonPatch.sourceSecondJet_apply]
  rw [← CalderonPatch.openChartSecondJet_apply hU hx
    ⟨finiteScalarFamily f c,finiteScalarFamily_contDiffOn f hf c⟩]
  rw [he,map_sum]
  simp only [map_smul,CalderonPatch.openChartSecondJet_apply,fs]

theorem sourceSecondJet_finiteScalarFamily_range
    {U : Set Y} (hU : IsOpen U) {x : Y} (hx : x ∈ U)
    (f : Fin k → Y → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    (CalderonPatch.sourceSecondJet hU hx (finiteScalarFamily f)
      (finiteScalarFamily_contDiffOn f hf)).range =
        Submodule.span ℝ (range fun i => CalderonPatch.smoothSecondJet hU hx (f i) (hf i)) := by
  apply le_antisymm
  · rintro v ⟨c,rfl⟩
    rw [sourceSecondJet_finiteScalarFamily hU hx f hf c]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    rw [sourceSecondJet_finiteScalarFamily hU hx f hf (Pi.single i 1)]
    simp [Pi.single_apply]

theorem finiteScalarFamily_harmonic
    {U : Set Y} (hU : IsOpen U) (g : CalderonN.MetricField (m+1))
    (f : Fin k → Y → ℝ) (hf : ∀ i, CalderonN.Harmonic U g (f i))
    (c : Fin k → ℝ) :
    CalderonN.Harmonic U g (finiteScalarFamily f c) := by
  let hs := fun i => (hf i).1
  refine ⟨finiteScalarFamily_contDiffOn f hs c,?_⟩
  intro x hx
  have hz : CalderonPatch.laplaceOnSecondJet g x
      (CalderonPatch.sourceSecondJet hU hx (finiteScalarFamily f)
        (finiteScalarFamily_contDiffOn f hs) c) = 0 := by
    rw [sourceSecondJet_finiteScalarFamily hU hx f hs c,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,CalderonPatch.smoothSecondJet_laplace,(hf i).2 x hx]
    simp
  rw [CalderonPatch.sourceSecondJet_apply,CalderonPatch.smoothSecondJet_laplace] at hz
  exact hz

end WeightedCalderon.GreenSource
end
