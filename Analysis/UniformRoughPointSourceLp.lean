module
public import ScalarMatrixCompactSupport
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Actual rough L2 source classes for a uniformly bounded point-source family.
The same chosen class satisfies every true compact-test point law, and its
norm budget is chosen BEFORE all poles and tests. Delta stays outside L2.
New assembly: Codex AI; Mathlib Apache-2.0 integration reused. -/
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

theorem exists_uniform_rough_L2_point_sources
    (V Q : Set E) (hV : IsOpen V) [IsFiniteMeasure (volume.restrict V)]
    (a : Fin 2 → Fin 2 → E → ℝ) (P R : E → E → ℝ)
    (hR : ∀ q ∈ Q,LocallyIntegrableOn (R q) V)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ q ∈ Q,∀ x ∈ V,|R q x| ≤ M)
    (hPoint : ∀ q ∈ Q,∀ phi : E → ℝ,ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ V →
      Integrable (fun x => P q x * scalarMatrixNegativeDivergence a phi x) ∧
      (∫ x,P q x * scalarMatrixNegativeDivergence a phi x) =
        phi q + ∫ x,R q x * phi x) :
    ∃ N ≥ 0,∀ q ∈ Q,∃ F : Lp ℝ 2 (volume.restrict V),
      (F : E → ℝ) =ᵐ[volume.restrict V] R q ∧ ‖F‖ ≤ N ∧
      ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ V →
        Integrable (fun x => P q x * scalarMatrixNegativeDivergence a phi x) ∧
        Integrable (fun x => F x * phi x) (volume.restrict V) ∧
        (∫ x,P q x * scalarMatrixNegativeDivergence a phi x) =
          phi q + ∫ x,F x * phi x ∂volume.restrict V := by
  have hconst : MemLp (fun _ : E => M) 2 (volume.restrict V) := memLp_const M
  let N := ‖hconst.toLp (fun _ : E => M)‖
  refine ⟨N,norm_nonneg _,?_⟩
  intro q hq
  have hBoundAE : ∀ᵐ x ∂volume.restrict V,‖R q x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    simpa only [Real.norm_eq_abs] using hBound q hq x hx
  have hm : MemLp (R q) 2 (volume.restrict V) :=
    MemLp.of_bound (hR q hq).aestronglyMeasurable M hBoundAE
  let F : Lp ℝ 2 (volume.restrict V) := hm.toLp (R q)
  have hNorm : ‖F‖ ≤ N := by
    change ‖hm.toLp (R q)‖ ≤ ‖hconst.toLp (fun _ : E => M)‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hm.coeFn_toLp,hconst.coeFn_toLp,hBoundAE] with x hfx hcx hx
    simpa only [hfx,hcx,Real.norm_eq_abs,abs_of_nonneg hM] using hx
  refine ⟨F,hm.coeFn_toLp,hNorm,?_⟩
  intro phi hphi hc hs
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hphi.continuous.continuousOn
  have hPhiBound (x : E) : ‖phi x‖ ≤ max B 0 := by
    by_cases hx : x ∈ tsupport phi
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_right _ _
  have hPhiMem : MemLp phi 2 (volume.restrict V) :=
    MemLp.of_bound hphi.continuous.aestronglyMeasurable (max B 0)
      (ae_of_all _ hPhiBound)
  have hPair : (∫ x,R q x * phi x) =
      ∫ x,F x * phi x ∂volume.restrict V := by
    have hSet : (∫ x in V,R q x * phi x) = ∫ x,R q x * phi x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero]
    rw [← hSet]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    exact congrArg (fun t : ℝ => t * phi x) hx.symm
  obtain ⟨hInt,hEq⟩ := hPoint q hq phi hphi hc hs
  refine ⟨hInt,(Lp.memLp F).integrable_mul hPhiMem,?_⟩
  exact hEq.trans (congrArg (fun t : ℝ => phi q + t) hPair)

end WeightedCalderon.DistributionRegularity
