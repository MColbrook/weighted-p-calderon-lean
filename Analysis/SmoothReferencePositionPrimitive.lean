module

public import NormalReferencePrimitive
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Genuine smooth position primitives and the actual mixed-row cancellation.
Every primitive is the displayed normal interval integral. Actual Schwarz
symmetry gives both the state derivative of its POSITION row and symmetry
of its two position derivatives; none of these rows is an assumed bridge.
These identities are the calculus input for the remaining reference-load
curl, not an integral negative-energy or boundary-regularity estimate.
Reuse pinned Mathlib Schwarz/FTC and attributed parameter integration.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

theorem contDiff_infty_normalReferencePrimitive {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (normalReferencePrimitive G) :=
  WeightedCalderon.Parametric.contDiff_primitive G hG

def normalReferencePositionPrimitive {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n))
    (ys : EuclideanSpace ℝ (Fin n)×ℝ) : EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (normalReferencePrimitive G) ys (v,0)

theorem contDiff_infty_normalReferencePositionPrimitive {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (normalReferencePositionPrimitive G v) := by
  exact ((contDiff_infty_normalReferencePrimitive G hG).fderiv_right (by simp)).clm_apply
    contDiff_const

theorem normalReferencePositionPrimitive_zero_state {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) (v y : EuclideanSpace ℝ (Fin n)) :
    normalReferencePositionPrimitive G v (y,0)=0 := by
  unfold normalReferencePositionPrimitive
  rw [fderiv_normalReferencePrimitive_position G (hG.of_le (by simp))]
  simp only [intervalIntegral.integral_same]

theorem fderiv_fderiv_apply_const_smooth
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : E→H) (hF : ContDiff ℝ ∞ F) (x v w : E) :
    fderiv ℝ (fun z => fderiv ℝ F z v) x w=
      fderiv ℝ (fderiv ℝ F) x w v := by
  let ev : (E→L[ℝ]H)→L[ℝ]H := ContinuousLinearMap.apply ℝ H v
  have hFD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x := hFD.differentiable (by simp) x
  have h := ev.hasFDerivAt.comp x hd.hasFDerivAt
  change HasFDerivAt (fun z => fderiv ℝ F z v)
    (ev.comp (fderiv ℝ (fderiv ℝ F) x)) x at h
  exact congrArg (fun L : E→L[ℝ]H => L w) h.fderiv

theorem fderiv_normalReferencePositionPrimitive_state {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) (y v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    fderiv ℝ (normalReferencePositionPrimitive G v) (y,s) (0,1)=
      fderiv ℝ G (y,s) (v,0) := by
  let P := normalReferencePrimitive G
  have hP : ContDiff ℝ ∞ P := contDiff_infty_normalReferencePrimitive G hG
  have hstate : (fun z => fderiv ℝ P z (0,1))=G := by
    funext z
    exact fderiv_normalReferencePrimitive_state G (hG.of_le (by simp)) z.1 z.2
  change fderiv ℝ (fun z => fderiv ℝ P z (v,0)) (y,s) (0,1)=_
  rw [fderiv_fderiv_apply_const_smooth P hP]
  rw [(hP.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0,1) (v,0)]
  rw [← fderiv_fderiv_apply_const_smooth P hP (y,s) (0,1) (v,0),hstate]

theorem fderiv_normalReferencePositionPrimitive_position_symm {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) (y v w : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    fderiv ℝ (normalReferencePositionPrimitive G v) (y,s) (w,0)=
      fderiv ℝ (normalReferencePositionPrimitive G w) (y,s) (v,0) := by
  let P := normalReferencePrimitive G
  have hP : ContDiff ℝ ∞ P := contDiff_infty_normalReferencePrimitive G hG
  change fderiv ℝ (fun z => fderiv ℝ P z (v,0)) (y,s) (w,0)=
    fderiv ℝ (fun z => fderiv ℝ P z (w,0)) (y,s) (v,0)
  rw [fderiv_fderiv_apply_const_smooth P hP,fderiv_fderiv_apply_const_smooth P hP]
  exact (hP.contDiffAt.isSymmSndFDerivAt (by simp)).eq (w,0) (v,0)

end WeightedCalderon.CriticalRegularity
