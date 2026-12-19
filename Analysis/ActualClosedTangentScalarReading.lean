module
public import ActualCoordinateScalarJet
public import FinitePositiveHolderExponent
public import PDE.FDeriv.Operators
public import Mathlib.MeasureTheory.Measure.OpenPos
/-! The actual C1 gradient and genuine open-set AE equality determine the SAME
tangent scalar at every closed-face point. This uses open positive Lebesgue
measure and continuity through the true halfball closure, not point evaluation
of an Lp class. The Riesz isometry transports actual derivative Holder bounds
to actual gradient bounds with identical constant and exponent.
Attributed Mathlib OpenPos, PDEAtlas coordinate identity and project real
halfball geometry/Riesz proofs reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace
open scoped NNReal ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
local instance {m : ℕ} : Fact (0 < m+1) := ⟨by omega⟩

theorem actual_gradient_continuous_of_C1
    {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ContDiff ℝ 1 w) :
    Continuous (gradient w) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.continuous.comp
    (hw.continuous_fderiv (by simp))

theorem actual_gradient_holder_of_actual_fderiv_holder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (w : E → ℝ) (C a : ℝ≥0) (hH : HolderWith C a (fderiv ℝ w)) :
    HolderWith C a (gradient w) := by
  apply holderOnWith_univ.mp
  apply actual_holderOnWith_of_norm_distance_bound
  intro x _ y _
  have he : ‖gradient w x-gradient w y‖=‖fderiv ℝ w x-fderiv ℝ w y‖ := by
    change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w x)-
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w y)‖=_
    rw [←map_sub,(InnerProductSpace.toDual ℝ E).symm.norm_map]
  rw [he]
  simpa only [dist_eq_norm] using hH.dist_le x y

theorem actual_tangent_scalar_eq_on_closed_halfball_of_ae
    {m : ℕ} (P : EuclideanSpace ℝ (Fin (m+1))) {R s : ℝ}
    (hR : 0 < R) (hs : s < R)
    (w θ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hw : ContDiff ℝ 1 w) (hθ : Continuous θ) (k : Fin (m+1))
    (hAE : θ =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)]
      PDE.partialDeriv k w) :
    EqOn θ (fun x => gradient w x k)
      (closedBall P s∩{x | 0 ≤ x (Fin.last m)}) := by
  have hGrad : Continuous (fun x => gradient w x k) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) k).comp
      (actual_gradient_continuous_of_C1 w hw)
  have hAE' : θ =ᵐ[volume.restrict (HalfSpace.upper (m+1)∩ball P R)]
      fun x => gradient w x k := by
    simpa only [domainMeasure,PDE.gradient_apply_eq_partialDeriv] using! hAE
  have hOpen : IsOpen (HalfSpace.upper (m+1)∩ball P R) :=
    (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hEq := MeasureTheory.Measure.eqOn_open_of_ae_eq hAE' hOpen hθ.continuousOn hGrad.continuousOn
  have hClosed := hEq.closure hθ hGrad
  intro x hx
  apply hClosed
  have hxBall : x ∈ ball P R := lt_of_le_of_lt hx.1 hs
  simpa only [inter_comm] using
    actual_open_ball_closed_upper_subset_halfball_closure P R ⟨hxBall,hx.2⟩

end WeightedCalderon.CriticalRegularity
