module
public import ActualCommonHigherSobolevExtension
public import ActualCommonSobolevScaledOperator
public import ActualScaledSobolevEmbedding
/-! Full smooth-domain D030, with a genuinely constructed simultaneous
rough Sobolev extension. All native weak rows have the exact h-weight
and h^(-dimension/2) bound. Actual L-infinity membership and essential
norm are retained. No atlas, extension, pointwise or scaled-bound
certificate is supplied. Codex AI;
Native's genuine common extension and the reviewed sharp dilation proof reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_sharp_scaled_derivative_embedding
    {d m j : ℕ} (D : SmoothBoundedDomain (d+1))
    (hOrder : ((d+1:ℕ):ℝ)/2+(j:ℝ)<(m:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h → h ≤ 1 →
      ∀ U : WkpSpaceOn (d+1) m 2 D.carrier,
      ∀ alpha : DerivIndex (d+1) m,alpha.toList.length ≤ j →
        (∀ᵐ x ∂domainMeasure (d+1) D.carrier,
          h^alpha.toList.length*|wkpCoordinateCLM alpha U x| ≤
            C*h^(-((d+1:ℕ):ℝ)/2)*localScaledHilbertNorm h U) ∧
        MemLp (fun x => h^alpha.toList.length*wkpCoordinateCLM alpha U x)
          (⊤ : ℝ≥0∞) (domainMeasure (d+1) D.carrier) ∧
        eLpNorm (fun x => h^alpha.toList.length*wkpCoordinateCLM alpha U x)
          (⊤ : ℝ≥0∞) (domainMeasure (d+1) D.carrier) ≤
          ENNReal.ofReal (C*h^(-((d+1:ℕ):ℝ)/2)*localScaledHilbertNorm h U) := by
  obtain ⟨T0,E,_hBaseRestriction,hBase,hRestriction⟩ :=
    exists_actual_smooth_domain_common_Sobolev_extension D m
  obtain ⟨CE,hCE,hEBound⟩ :=
    exists_actual_common_Sobolev_uniform_scaled_bound isOpen_univ T0 E hBase
  obtain ⟨CW,hCW,hWholeBound⟩ :=
    exists_actual_whole_scaled_derivative_embedding (n:=d+1) (m:=m) (j:=j) hOrder
  refine ⟨CW*CE,mul_pos hCW hCE,?_⟩
  intro h hh hh1 U alpha hAlpha
  let top : Fin (m+1) := ⟨m,Nat.lt_succ_self m⟩
  let W := E top U
  have hState : restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (Space (d+1)))) W=U :=
    congrArg (fun L : WkpSpaceOn (d+1) m 2 D.carrier →L[ℝ]
      WkpSpaceOn (d+1) m 2 D.carrier => L U) (hRestriction top)
  have hRow : restrictDerivLp (subset_univ (D.carrier : Set (Space (d+1))))
      (wkpCoordinateCLM alpha W)=wkpCoordinateCLM alpha U :=
    congrArg (wkpCoordinateCLM alpha) hState
  have hAgree : (wkpCoordinateCLM alpha W : Space (d+1)→ℝ)
      =ᵐ[domainMeasure (d+1) D.carrier] (wkpCoordinateCLM alpha U : Space (d+1)→ℝ) := by
    have hr := restrictDerivLp_apply_ae
      (subset_univ (D.carrier : Set (Space (d+1)))) (wkpCoordinateCLM alpha W)
    rw [hRow] at hr
    exact hr.symm
  have hWhole : ∀ᵐ x ∂domainMeasure (d+1) D.carrier,
      h^alpha.toList.length*|wkpCoordinateCLM alpha W x| ≤
        CW*h^(-((d+1:ℕ):ℝ)/2)*scaledHilbertNorm h W :=
    ae_restrict_of_ae (hWholeBound h hh W alpha hAlpha)
  have hNorm : scaledHilbertNorm h W ≤ CE*localScaledHilbertNorm h U :=
    hEBound h hh.le hh1 U
  have hBudget : CW*h^(-((d+1:ℕ):ℝ)/2)*scaledHilbertNorm h W ≤
      (CW*CE)*h^(-((d+1:ℕ):ℝ)/2)*localScaledHilbertNorm h U :=
    (mul_le_mul_of_nonneg_left hNorm
      (mul_nonneg hCW.le (Real.rpow_nonneg hh.le _))).trans_eq (by ring)
  have hBound : ∀ᵐ x ∂domainMeasure (d+1) D.carrier,
      h^alpha.toList.length*|wkpCoordinateCLM alpha U x| ≤
        (CW*CE)*h^(-((d+1:ℕ):ℝ)/2)*localScaledHilbertNorm h U := by
    filter_upwards [hWhole,hAgree] with x hx hy
    rw [hy] at hx
    exact hx.trans hBudget
  have hNormBound : ∀ᵐ x ∂domainMeasure (d+1) D.carrier,
      ‖h^alpha.toList.length*wkpCoordinateCLM alpha U x‖ ≤
        (CW*CE)*h^(-((d+1:ℕ):ℝ)/2)*localScaledHilbertNorm h U := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hh.le _)] using hBound
  have hMeas : AEStronglyMeasurable
      (fun x => h^alpha.toList.length*wkpCoordinateCLM alpha U x)
      (domainMeasure (d+1) D.carrier) :=
    (Lp.aestronglyMeasurable (wkpCoordinateCLM alpha U)).const_mul _
  refine ⟨hBound,memLp_top_of_bound hMeas _ hNormBound,?_⟩
  rw [eLpNorm_exponent_top hMeas]
  exact eLpNormEssSup_le_of_ae_bound hNormBound

end WeightedCalderon.Friedrichs
end
