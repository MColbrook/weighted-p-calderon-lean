module
public import ExteriorFullEnergyPairSource
/-! Literal conjugation of a fixed full-pair form and its SAME all-dual
source inverse. No new inverse is chosen, and all functionals/tests remain.
Codex AI; bounded bilinear composition and actual energy inverse are attributed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E F J N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [NormedAddCommGroup N] [NormedSpace ℝ N]

def transportedPairForm (e : E ≃ₗᵢ[ℝ] F) (b : E→L[ℝ]StrongDual ℝ E) :
    F→L[ℝ]StrongDual ℝ F :=
  b.bilinearComp e.symm.toContinuousLinearEquiv.toContinuousLinearMap e.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem transportedPairForm_apply (e : E ≃ₗᵢ[ℝ] F)
    (b : E→L[ℝ]StrongDual ℝ E) (u v : F) :
    transportedPairForm e b u v=b (e.symm u) (e.symm v) := rfl

def transportedPairSource (e : E ≃ₗᵢ[ℝ] F)
    (S : StrongDual ℝ E→L[ℝ]E) : StrongDual ℝ F→L[ℝ]F :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp (S.comp
    ((ContinuousLinearMap.compL ℝ E F ℝ).flip e.toContinuousLinearEquiv.toContinuousLinearMap))

theorem transportedPairSource_equation (e : E ≃ₗᵢ[ℝ] F)
    (b : E→L[ℝ]StrongDual ℝ E) (S : StrongDual ℝ E→L[ℝ]E)
    (hS : ∀ ell : StrongDual ℝ E,∀ v,b (S ell) v=ell v) :
    ∀ ell : StrongDual ℝ F,∀ v,
      transportedPairForm e b (transportedPairSource e S ell) v=ell v := by
  intro ell v
  have h := hS (ell.comp e.toContinuousLinearEquiv.toContinuousLinearMap) (e.symm v)
  simpa only [transportedPairForm,transportedPairSource,
    ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply] using! h

theorem transportedPairSource_unique (e : E ≃ₗᵢ[ℝ] F)
    (b : E→L[ℝ]StrongDual ℝ E) (S : StrongDual ℝ E→L[ℝ]E)
    (hUnique : ∀ (ell : StrongDual ℝ E) (u : E),
      (∀ v,b u v=ell v) → u=S ell)
    (ell : StrongDual ℝ F) (u : F)
    (hu : ∀ v,transportedPairForm e b u v=ell v) :
    u=transportedPairSource e S ell := by
  have h : e.symm u=S (ell.comp e.toContinuousLinearEquiv.toContinuousLinearMap) := by
    apply hUnique
    intro v
    simpa only [transportedPairForm_apply,LinearIsometryEquiv.symm_apply_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hu (e v)
  calc
    u=e (e.symm u) := (e.apply_symm_apply u).symm
    _=e (S (ell.comp e.toContinuousLinearEquiv.toContinuousLinearMap)) := congrArg e h
    _=transportedPairSource e S ell := rfl

theorem transportedPairForm_symmetric (e : E ≃ₗᵢ[ℝ] F)
    (b : E→L[ℝ]StrongDual ℝ E) (hb : ∀ u v,b u v=b v u) :
    ∀ u v,transportedPairForm e b u v=transportedPairForm e b v u :=
  fun u v => hb (e.symm u) (e.symm v)

theorem transportedPairForm_coercive (e : E ≃ₗᵢ[ℝ] F)
    (b : E→L[ℝ]StrongDual ℝ E) (hb : IsCoercive b) :
    ∃ c : ℝ,0<c ∧ ∀ u,c*‖u‖^2≤transportedPairForm e b u u := by
  obtain ⟨c,hc,hBound⟩ := hb
  refine ⟨c,hc,?_⟩
  intro u
  simpa only [transportedPairForm_apply,LinearIsometryEquiv.norm_map,pow_two,mul_assoc]
    using hBound (e.symm u)

def exteriorDualInjection : StrongDual ℝ J→L[ℝ]StrongDual ℝ (J×N) :=
  (ContinuousLinearMap.compL ℝ (J×N) J ℝ).flip (ContinuousLinearMap.fst ℝ J N)

theorem exteriorDualInjection_apply (ell : StrongDual ℝ J) (v : J×N) :
    exteriorDualInjection ell v=ell v.1 := rfl

end PalomarPaper
