module
public import FullPaperWeakDNSourceBridge
public import SmoothBallAtlas
/-! A genuine smooth bounded domain with EXACT ball carrier.
The regular defining function proof adapts nativeBallSmoothGraphBoundary
(SmoothBallAtlas), retaining PDEAtlas Team Apache-2.0 attribution.
The sign is chosen for the original rho<0 domain convention. No atlas,
smoothness, nonemptiness or connectedness certificate is an input.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Metric TopologicalSpace
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem ball_hasSmoothBoundary (P : Space (m+1)) (r : ℝ) (hr : 0<r) :
    HasSmoothBoundary (⟨ball P r,isOpen_ball⟩ : Opens (Space (m+1))) := by
  let rho : Space (m+1)→ℝ := fun x => ‖x-P‖^2-r^2
  have hRho : ContDiff ℝ ∞ rho :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  intro x hx
  change x∈frontier (ball P r) at hx
  have hxR : ‖x-P‖=r := by
    simpa only [frontier_ball P hr.ne',mem_sphere,dist_eq_norm] using hx
  refine ⟨⊤,mem_univ x,rho,hRho.contDiffOn,?_,?_,?_⟩
  · simp only [rho,hxR,sub_self]
  · change fderivWithin ℝ rho univ x≠0
    rw [fderivWithin_univ]
    intro hzero
    have hd := (((hasStrictFDerivAt_norm_sq (x-P)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const P))).sub_const (r^2)
    have he := congrArg (fun L : Space (m+1)→L[ℝ]ℝ => L (x-P))
      (hd.fderiv.symm.trans hzero)
    simp only [ContinuousLinearMap.comp_apply,sub_apply,ContinuousLinearMap.id_apply,
      zero_apply,ContinuousLinearMap.add_apply,innerSL_apply_apply,two_smul,real_inner_self_eq_norm_sq,hxR] at he
    nlinarith [sq_pos_of_pos hr]
  · ext y
    change (y∈univ ∧ y∈ball P r) ↔ (y∈univ ∧ rho y<0)
    simp only [mem_univ,true_and,mem_ball,dist_eq_norm]
    dsimp only [rho]
    constructor <;> intro hy <;> nlinarith [norm_nonneg (y-P)]

def ballSmoothBoundedDomain (P : Space (m+1)) (r : ℝ) (hr : 0<r) :
    SmoothBoundedDomain (m+1) where
  carrier := ⟨ball P r,isOpen_ball⟩
  nonempty := ⟨P,by change P∈ball P r; exact mem_ball_self hr⟩
  bounded := isBounded_ball
  connected := ⟨⟨P,by change P∈ball P r; exact mem_ball_self hr⟩,
    (convex_ball P r).isPreconnected⟩
  smoothBoundary := ball_hasSmoothBoundary P r hr

theorem ballSmoothBoundedDomain_carrier (P : Space (m+1)) (r : ℝ) (hr : 0<r) :
    ((ballSmoothBoundedDomain P r hr).carrier : Set (Space (m+1)))=ball P r := rfl

end PalomarPaper
end
