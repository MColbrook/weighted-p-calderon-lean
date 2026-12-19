module
public import ActualSharpScaledRelativeGradient
public import ActualAllRealOrderSemiclassicalQuadraticCorrection
/-! D145 for ANY genuine C1 reading of the SAME native correction.
Open-set AE uniqueness and actual gradient germ equality transfer
the sharp estimate, so the original flux representative is retained.
Codex AI; Mathlib open-positive AE uniqueness. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs WeightedCalderon.Nonlinear
open scoped ENNReal Sobolev ContDiff InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_sharp_bound_for_same_scaled_correction_reading
    {n k : ℕ} [NeZero n] {Ω V : Set (ℝ^n)}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (hk : (n:ℝ)<2*(k:ℝ)) (hm : 3+n/2 ≤ k+1) :
    ∃ C : ℝ,0<C ∧ ∀ U : WkpSpaceOn n (k+1) 2 Ω,
      ∀ r : (ℝ^n)→ℝ,ContDiff ℝ 1 r →
        r=ᵐ[domainMeasure n Ω] baseRepresentative U →
        ∀ h : ℝ,0<h → h ≤ 1 → ∀ a : Fin n,∀ x∈V,
          ‖relativeGradient a h r x‖ ≤
            C*h^(-(n:ℝ)/2)*localScaledHilbertNorm h U := by
  obtain ⟨C,hC,hReader⟩ :=
    exists_actual_sharp_local_scaled_relativeGradient_reading hΩ hV hVc hVΩ hk hm
  refine ⟨C,hC,?_⟩
  intro U r hr hRep
  obtain ⟨f,hf,hfRep,hBound⟩ := hReader U
  have hRV : r=ᵐ[domainMeasure n V] baseRepresentative U :=
    hRep.filter_mono (ae_mono (Measure.restrict_mono
      (fun x hx => hVΩ (subset_closure hx)) le_rfl))
  have hEq : EqOn r f V := Measure.eqOn_open_of_ae_eq (hRV.trans hfRep.symm)
    hV hr.continuous.continuousOn hf.continuous.continuousOn
  intro h hh hh1 a x hx
  have hGerm : r=ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (hV.mem_nhds hx) (fun _ hy => hEq hy)
  have hRel : relativeGradient a h r x=relativeGradient a h f x := by
    rw [relativeGradient,relativeGradient,hEq hx,hGerm.gradient_eq]
  rw [hRel]
  exact hBound h hh hh1 a x

theorem exists_actual_same_scaled_correction_relativeGradient_small
    {n k : ℕ} [NeZero n] {Ω V : Set (ℝ^n)}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (hk : (n:ℝ)<2*(k:ℝ)) (hm : 3+n/2 ≤ k+1)
    (M D eta : ℝ) (hM : (n:ℝ)/2 < M) (hD : 0 ≤ D) (hEta : 0<eta) :
    ∃ C epsilon : ℝ,0<C ∧ 0<epsilon ∧ epsilon ≤ 1 ∧
      ∀ h : ℝ,0<h → h ≤ epsilon →
      ∀ U : WkpSpaceOn n (k+1) 2 Ω,localScaledHilbertNorm h U ≤ D*h^M →
      ∀ r : (ℝ^n)→ℝ,ContDiff ℝ 1 r →
        r=ᵐ[domainMeasure n Ω] baseRepresentative U →
        ∀ a : Fin n,∀ x∈V,
          ‖relativeGradient a h r x‖ ≤ C*h^(M-(n:ℝ)/2) ∧
          ‖relativeGradient a h r x‖ ≤ eta := by
  obtain ⟨CR,hCR,hReading⟩ :=
    exists_actual_sharp_bound_for_same_scaled_correction_reading hΩ hV hVc hVΩ hk hm
  let C := CR*D+1
  have hC : 0<C := by dsimp only [C]; positivity
  obtain ⟨epsilon,he,he1,hSmall⟩ :=
    exists_actual_positive_rpow_threshold C (M-(n:ℝ)/2) eta (by linarith) hEta
  refine ⟨C,epsilon,hC,he,he1,?_⟩
  intro h hh hhe U hU r hr hRep a x hx
  have hBudget : CR*h^(-(n:ℝ)/2)*localScaledHilbertNorm h U ≤ C*h^(M-(n:ℝ)/2) := by
    calc
      _ ≤ CR*h^(-(n:ℝ)/2)*(D*h^M) :=
        mul_le_mul_of_nonneg_left hU (mul_nonneg hCR.le (Real.rpow_nonneg hh.le _))
      _ = (CR*D)*h^(M-(n:ℝ)/2) := by
        rw [show M-(n:ℝ)/2=(-((n:ℝ)/2))+M by ring,Real.rpow_add hh]
        ring
      _ ≤ C*h^(M-(n:ℝ)/2) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.rpow_nonneg hh.le _)
  have hSharp := (hReading U r hr hRep h hh (hhe.trans he1) a x hx).trans hBudget
  exact ⟨hSharp,hSharp.trans (hSmall h hh hhe)⟩

end WeightedCalderon.Profile
end
