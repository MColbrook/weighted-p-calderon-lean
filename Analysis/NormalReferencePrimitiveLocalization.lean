module

public import NormalReferencePrimitive
public import JointFluxLocalization

/-! A constructed compact C1 Lipschitz normal-reference primitive, fixing zero.
Its value and EVERY Frechet row agree with the actual interval primitive
on a whole position neighborhood and the prescribed open scalar state ball.
The generic globally C1 flux/reference inputs are explicit; no primitive
extension, derivative identity, Lip bound, H1 graph or zero trace is assumed.
The primitive vanishes at scalar state zero but its boundary trace at an
unknown normal state is not asserted to vanish.
Reuse attributed compact joint localization and actual C1/FTC primitives.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_localized_normal_reference_primitive {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hF : ContDiff ℝ 1 F)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hr : ContDiff ℝ 1 r) (k : Fin n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (R : ℝ) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (J : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n)) (C : ℝ≥0),
      IsOpen V ∧ K⊆V ∧ ContDiff ℝ 1 J ∧ HasCompactSupport J ∧
      LipschitzWith C J ∧ J 0=0 ∧
      (∀ y∈V,∀ s : ℝ,|s|≤R →
        J (y,s)=∫ t in (0 : ℝ)..s,F (y,r y+t • EuclideanSpace.single k 1)) ∧
      (∀ y∈V,∀ s : ℝ,|s|<R →
        (∀ v : EuclideanSpace ℝ (Fin n),
          fderiv ℝ J (y,s) (v,0)=
            ∫ t in (0 : ℝ)..s,fderiv ℝ F
              (y,r y+t • EuclideanSpace.single k 1) (v,fderiv ℝ r y v)) ∧
        fderiv ℝ J (y,s) (0,1)=F (y,r y+s • EuclideanSpace.single k 1)) := by
  let G := normalReferenceFlux F r k
  let P := normalReferencePrimitive G
  have hG : ContDiff ℝ 1 G := contDiff_one_normalReferenceFlux F hF r hr k
  have hP : ContDiff ℝ 1 P := contDiff_one_normalReferencePrimitive G hG
  have hP0 : P (0,0)=0 := by simp only [P,normalReferencePrimitive,intervalIntegral.integral_same]
  obtain ⟨V,J,C,hV,hKV,_hVU,hJ,hJc,hLip,hJ0,heq,hd⟩ :=
    exists_actual_compact_joint_flux_localization K univ hK isOpen_univ
      (subset_univ K) P hP.contDiffOn hP0 R
  refine ⟨V,J,C,hV,hKV,hJ,hJc,hLip,hJ0,?_,?_⟩
  · intro y hy s hs
    exact heq y hy s (by simpa only [Real.norm_eq_abs] using hs)
  · intro y hy s hs
    have hD := hd y hy s (by simpa only [Real.norm_eq_abs] using hs)
    constructor
    · intro v
      rw [hD]
      change fderiv ℝ (normalReferencePrimitive G) (y,s) (v,0)=_
      rw [fderiv_normalReferencePrimitive_position G hG y v s]
      apply intervalIntegral.integral_congr
      intro t _
      exact fderiv_normalReferenceFlux_position F hF r hr k y v t
    · rw [hD]
      exact fderiv_normalReferencePrimitive_state G hG y s

end WeightedCalderon.CriticalRegularity
