module
public import PlanarLogResidualMeasurable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic

/-! Actual rough L2 residual classes and a common norm budget from the
constructed measurable zero extension and true bounded residual. The budget is
the norm of one genuine constant L2 class on the fixed observation set, so it
is independent of the residual/pole. No source class or norm certificate is
assumed. New assembly: Codex AI; Mathlib Apache-2.0 reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_planarCoefficientResidual_L2
    (S : Set E) (hS : IsOpen S) (b : Fin 2 → Fin 2 → E → ℝ)
    (hb : ∀ i j, ContDiffOn ℝ ∞ (b i j) S)
    (B : Set E) (hB : MeasurableSet B) (hBS : B ⊆ S)
    [IsFiniteMeasure (volume.restrict B)] (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x ∈ B,|planarCoefficientResidual b x| ≤ C) :
    ∃ F : Lp ℝ 2 (volume.restrict B),
      (F : E → ℝ) =ᵐ[volume.restrict B] planarCoefficientResidual b ∧
      ‖F‖ ≤ ‖(memLp_const C : MemLp (fun _ : E => C) 2 (volume.restrict B)).toLp (fun _ : E => C)‖ := by
  let f := planarResidualZeroExtension S b
  have hf : AEStronglyMeasurable f (volume.restrict B) :=
    (measurable_planarResidualZeroExtension S hS b hb).aestronglyMeasurable
  have hEq : f =ᵐ[volume.restrict B] planarCoefficientResidual b := by
    filter_upwards [ae_restrict_mem hB] with x hx
    exact planarResidualZeroExtension_eqOn S b (hBS hx)
  have hBoundAE : ∀ᵐ x ∂volume.restrict B,‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hB,hEq] with x hx he
    simpa only [he,Real.norm_eq_abs] using hBound x hx
  have hm : MemLp f 2 (volume.restrict B) := MemLp.of_bound hf C hBoundAE
  let F : Lp ℝ 2 (volume.restrict B) := hm.toLp f
  have hconst : MemLp (fun _ : E => C) 2 (volume.restrict B) := memLp_const C
  refine ⟨F,hm.coeFn_toLp.trans hEq,?_⟩
  change ‖hm.toLp f‖ ≤ ‖hconst.toLp (fun _ : E => C)‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hm.coeFn_toLp,hconst.coeFn_toLp,hBoundAE] with x hfx hcx hx
  simpa only [hfx,hcx,Real.norm_eq_abs,abs_of_nonneg hC] using hx

end WeightedCalderon.DistributionRegularity
