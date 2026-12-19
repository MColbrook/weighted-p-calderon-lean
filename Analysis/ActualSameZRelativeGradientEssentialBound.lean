module
public import ActualSameScaledCorrectionRelativeGradient
/-! Literal D145 first norm link for the SAME selected z and physical reading.
Actual E/Mp bounds supply the original local Hh(z), rather than a bound for
an unrelated reading. Constants precede all h/operators/states/readings.
Pointwise closure and genuine essential-supremum bounds are retained. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_same_z_relativeGradient_essential_bound
    {n k : ℕ} [NeZero n] {Ω V : Set (ℝ^n)}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (hk : (n:ℝ)<2*(k:ℝ)) (hm : 3+n/2 ≤ k+1) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h → h ≤ 1 →
      ∀ Cm : ℝ,0≤Cm →
      ∀ (E : WkpSpaceOn n (k+1) 2 V →L[ℝ] WkpSpaceOn n (k+1) 2 Ω)
        (Mp : WkpSpaceOn n (k+1) 2 Ω →L[ℝ] WkpSpaceOn n (k+1) 2 Ω),
        (∀ U,localScaledHilbertNorm h (E U) ≤ Cm*localScaledHilbertNorm h U) →
        (∀ U,localScaledHilbertNorm h (Mp U) ≤ Cm*localScaledHilbertNorm h U) →
        ∀ (z : WkpSpaceOn n (k+1) 2 V) (r : (ℝ^n)→ℝ),
        ContDiff ℝ 1 r →
        r=ᵐ[domainMeasure n Ω] baseRepresentative (Mp (E z)) →
        (∀ a : Fin n,∀ x∈closure V,
          ‖relativeGradient a h r x‖ ≤
            C*Cm^2*h^(-(n:ℝ)/2)*localScaledHilbertNorm h z) ∧
        ∀ a : Fin n,
          MemLp (relativeGradient a h r) (⊤ : ℝ≥0∞) (domainMeasure n V) ∧
          eLpNormEssSup (relativeGradient a h r) (domainMeasure n V) ≤
            ENNReal.ofReal (C*Cm^2*h^(-(n:ℝ)/2)*localScaledHilbertNorm h z) := by
  obtain ⟨C,hC,hSharp⟩ :=
    exists_actual_sharp_bound_for_same_scaled_correction_reading hΩ hV hVc hVΩ hk hm
  refine ⟨C,hC,?_⟩
  intro h hh hh1 Cm hCm E Mp hE hMp z r hr hRead
  let B : ℝ := C*Cm^2*h^(-(n:ℝ)/2)*localScaledHilbertNorm h z
  have hNative : localScaledHilbertNorm h (Mp (E z)) ≤
      Cm^2*localScaledHilbertNorm h z := by
    calc
      _ ≤ Cm*localScaledHilbertNorm h (E z) := hMp (E z)
      _ ≤ Cm*(Cm*localScaledHilbertNorm h z) :=
        mul_le_mul_of_nonneg_left (hE z) hCm
      _ = _ := by ring
  have hBudget : C*h^(-(n:ℝ)/2)*localScaledHilbertNorm h (Mp (E z)) ≤ B :=
    (mul_le_mul_of_nonneg_left hNative
      (mul_nonneg hC.le (Real.rpow_nonneg hh.le _))).trans_eq (by dsimp only [B]; ring)
  have hGrad : Continuous (gradient r) := by
    simpa only [gradient,Function.comp_def] using!
      (InnerProductSpace.toDual ℝ (ℝ^n)).symm.continuous.comp
        (hr.continuous_fderiv one_ne_zero)
  have hCont (a : Fin n) : Continuous (relativeGradient a h r) := by
    unfold relativeGradient
    exact (hr.continuous.smul continuous_const).add (hGrad.const_smul h)
  have hPoint (a : Fin n) (x : ℝ^n) (hx : x∈V) :
      ‖relativeGradient a h r x‖ ≤ B :=
    (hSharp (Mp (E z)) r hr hRead h hh hh1 a x hx).trans hBudget
  have hClosed (a : Fin n) (x : ℝ^n) (hx : x∈closure V) :
      ‖relativeGradient a h r x‖ ≤ B :=
    closure_minimal (fun y hy => hPoint a y hy)
      (isClosed_le (hCont a).norm continuous_const) hx
  refine ⟨hClosed,?_⟩
  intro a
  have hAE : ∀ᵐ x∂domainMeasure n V, ‖relativeGradient a h r x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    exact hClosed a x (subset_closure hx)
  have hMeas : AEStronglyMeasurable (relativeGradient a h r) (domainMeasure n V) :=
    (hCont a).aestronglyMeasurable
  exact ⟨memLp_top_of_bound hMeas B hAE,eLpNormEssSup_le_of_ae_bound hAE⟩

end WeightedCalderon.Profile
end
