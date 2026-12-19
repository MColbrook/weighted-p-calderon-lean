module
public import ActualNormalPrimitiveFlatHolder
public import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic
/-! A genuine continuous extension of a scalar Holder source from a closed
flat halfball. The original source is retained pointwise on a closed
neighbourhood; no global source regularity is assumed. Mathlib's real
Tietze extension theorem is reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_continuous_extension_of_flat_holder_scalar
    (P : E) {R : ℝ} (hR : 0<R) (f : E→ℝ)
    {K γ : ℝ≥0} (hγ0 : 0<γ)
    (hHolder : HolderOnWith K γ f (nativeClosedUpperBall P (4*R))) :
    ∃ F : E→ℝ, Continuous F ∧
      EqOn F f ({x : E | 0≤x (PDE.Common.lastIndex (n := m+1))} ∩
        closedBall P (2*R)) := by
  let T : Set E :=
    {x | 0≤x (PDE.Common.lastIndex (n := m+1))} ∩ closedBall P (2*R)
  have hTC : IsClosed T := by
    have hc : Continuous (fun x : E => x (PDE.Common.lastIndex (n := m+1))) :=
      (EuclideanSpace.proj (PDE.Common.lastIndex (n := m+1))).continuous
    exact (isClosed_le continuous_const hc).inter isClosed_closedBall
  have hTSub : T⊆nativeClosedUpperBall P (4*R) := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have hd : dist x P≤2*R := hx.2
    change dist x P<4*R
    linarith only [hd,hR]
  have hfC : ContinuousOn f T := (hHolder.continuousOn hγ0).mono hTSub
  let fT : C(T,ℝ) := ⟨fun x => f x,hfC.restrict⟩
  obtain ⟨F,hF⟩ := fT.exists_restrict_eq hTC
  refine ⟨F,F.continuous,?_⟩
  intro x hx
  exact congrArg (fun H : C(T,ℝ) => H ⟨x,hx⟩) hF

end WeightedCalderon.CriticalRegularity
