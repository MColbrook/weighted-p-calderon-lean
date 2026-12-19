module

public import JointFluxLocalization
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Genuine joint localization after subtracting ONE CONSTANT vector.
The original position-dependent flux need not vanish at state zero.
Subtracting its value at the joint origin fixes zero while preserving
EVERY Frechet derivative. The compact joint localization is constructed
from true local C1 data. Unlike subtracting a position-dependent datum
flux, this operation introduces no derivative of that datum flux in a
local divergence equation. That PDE passage is proved separately; this
leaf states only the actual function/derivative construction.
Reuse attributed actual smooth compact localization and Mathlib constant
translation of Frechet derivatives. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem exists_actual_centered_joint_flux_localization
    {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K O : Set E) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (T : E×G → H) (hT : ContDiffOn ℝ 1 T (O ×ˢ (univ : Set G))) (R : ℝ) :
    ∃ (V : Set E) (J : E×G → H) (C : ℝ≥0),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧ ContDiff ℝ 1 J ∧ HasCompactSupport J ∧
      LipschitzWith C J ∧ J 0=0 ∧
      (∀ y ∈ V,∀ z : G,‖z‖ ≤ R → J (y,z)=T (y,z)-T (0,0)) ∧
      (∀ y ∈ V,∀ z : G,‖z‖ < R → fderiv ℝ J (y,z)=fderiv ℝ T (y,z)) := by
  obtain ⟨V,J,C,hV,hKV,hVO,hJ,hJc,hLip,hJ0,heq,hderiv⟩ :=
    exists_actual_compact_joint_flux_localization K O hK hO hKO
      (fun z => T z-T (0,0)) (hT.sub contDiffOn_const) (sub_self _) R
  refine ⟨V,J,C,hV,hKV,hVO,hJ,hJc,hLip,hJ0,heq,?_⟩
  intro y hy z hz
  simpa only [fderiv_sub_const] using hderiv y hy z hz

end WeightedCalderon.CriticalRegularity
