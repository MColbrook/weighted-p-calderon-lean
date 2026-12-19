module

public import SmoothCappedNormalReferenceFlux

/-! Actual local reference derivatives on the TRUE chart target.
Position/state composition preserves smoothness on the displayed product
window. The position row is the genuine Frechet derivative of the actual
fixed-state position section, proved at the point from differentiability.
No globally smooth raw Piola field is assumed.
Reuse attributed actual smooth target calculus and real chain rule.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

theorem contDiffOn_infty_normalReferenceFlux_position {n : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin n)))
    (T : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hT : ContDiffOn ℝ ∞ T (O ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))))
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hr : ContDiff ℝ ∞ r) (k : Fin n) :
    ContDiffOn ℝ ∞ (normalReferenceFlux T r k) (O ×ˢ (univ : Set ℝ)) := by
  apply hT.comp
    ((contDiff_fst.prodMk
      ((hr.comp contDiff_fst).add (contDiff_snd.smul contDiff_const))).contDiffOn)
  intro z hz
  exact ⟨hz.1,mem_univ _⟩

theorem fderiv_section_position_of_differentiableAt {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (y v : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hG : DifferentiableAt ℝ G (y,t)) :
    fderiv ℝ G (y,t) (v,0)=fderiv ℝ (fun yy => G (yy,t)) y v := by
  have hpair : HasFDerivAt (fun yy : EuclideanSpace ℝ (Fin n) => (yy,t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) y := by
    simpa using ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
      (x := y)).add_const (0,t)
  have h := hG.hasFDerivAt.comp y hpair
  change HasFDerivAt (fun yy => G (yy,t)) _ y at h
  have hh := congrArg (fun L : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n) => L v) h.fderiv
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,Function.comp_apply] using hh.symm

theorem fderiv_actual_capped_normal_reference_position {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0<ε) (hL : 0<L)
    (b : EuclideanSpace ℝ (Fin n)→ℝ) (hb : ContDiff ℝ ∞ b)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hr : ContDiff ℝ ∞ r) (k : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y∈E.target)
    (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (normalReferenceFlux (cappedUnshiftedChartFlux E p ε L b) r k) (y,t) (v,0)=
      fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p ε L b
        (yy,r yy+t • EuclideanSpace.single k 1)) y v := by
  have hRaw := contDiffOn_infty_normalReferenceFlux_position E.target
    (cappedUnshiftedChartFlux E p ε L b)
    (contDiffOn_infty_cappedUnshiftedChartFlux E hE hEi p ε L hε hL b hb) r hr k
  exact fderiv_section_position_of_differentiableAt _ y v t
    ((hRaw.contDiffAt ((E.open_target.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp))

end WeightedCalderon.CriticalRegularity
