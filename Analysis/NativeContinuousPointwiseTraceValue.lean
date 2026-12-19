module
public import NativeHalfspaceVerticalValue
public import PhysicalProjectedDatumDerivative
public import ProjectedDatumCoreGeometry
public import ContinuousOpenOrder

/-! True zero-trace Sobolev vertical integration gives the pointwise trace error
for an actual continuous representative. The variable right side is the true
height. Projection bounds and the window constant are constructed before states.
No trace value identity or pointwise value bound is supplied as a certificate.
Codex AI; reuses the attributed actual ACL proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_continuous_pointwise_trace_value_bound {m : ℕ} :
    ∃ (Pflat : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1))) (c : ℝ),
      (∀ x,Pflat x = joinTangentialNormal ((splitTangentialNormal x).1,0)) ∧
      0 < c ∧ c ≤ 1 ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn →
      ∀ (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R M : ℝ),0 < R → 0 ≤ M →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) R →
        |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x| ≤ M) →
      ∀ vc : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContinuousOn vc (ball (joinTangentialNormal (z,0)) R ∩ HalfSpace.upper (m+1)) →
      vc =ᵐ[domainMeasure (m+1) (ball (joinTangentialNormal (z,0)) R ∩ HalfSpace.upper (m+1))]
        wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) →
      ∀ x ∈ ball (joinTangentialNormal (z,0)) (c*R) ∩ HalfSpace.upper (m+1),
        |vc x-f (Pflat x)| ≤ M*x (Fin.last m) := by
  classical
  obtain ⟨Pflat,hFlat⟩ := exists_actual_zero_normal_projection_clm (m := m)
  obtain ⟨B,hB,hVertical⟩ := exists_actual_native_halfspace_vertical_value_bound (m := m)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let Cp : ℝ := max ‖Pflat‖ 1
  have hCp1 : 1 ≤ Cp := le_max_right _ _
  have hCp : 0 < Cp := zero_lt_one.trans_le hCp1
  let c : ℝ := 1/(16*B*Cp)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hpc : Cp*c = 1/(16*B) := by dsimp only [c]; field_simp
  have hcB : c ≤ 1/(16*B) := by
    have hh := mul_le_mul_of_nonneg_right hCp1 hc.le
    simpa only [one_mul,hpc] using hh
  have hc1 : c ≤ 1 := hcB.trans
    ((div_le_one (by positivity : 0 < 16*B)).mpr (by linarith only [hB]))
  refine ⟨Pflat,c,hFlat,hc,hc1,?_⟩
  intro W H hW f hf hfc hH z R M hR hM hCap vc hvc hvcAE
  let P := joinTangentialNormal (z,0)
  let O := ball P R ∩ HalfSpace.upper (m+1)
  let Or := ball P (c*R) ∩ HalfSpace.upper (m+1)
  have hO : IsOpen O := isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))
  have hOr : IsOpen Or := isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))
  have hSmall : Or ⊆ O := inter_subset_inter_left _
    (ball_subset_ball (mul_le_of_le_one_left hR.le hc1))
  have hPflatP : Pflat P = P := by rw [hFlat P]; simp only [P,split_joinTangentialNormal]
  have hPnormal : P (Fin.last m) = 0 := by simp only [P,joinTangentialNormal_last]
  have hWindow : ∀ x ∈ Or,dist (splitTangentialNormal x).1 z < R/(4*B) ∧
      0 < x (Fin.last m) ∧ x (Fin.last m) ≤ R/(4*B) := by
    intro x hx
    have hTan : dist (splitTangentialNormal x).1 z < R/(4*B) := by
      calc
        _ = dist (Pflat x) (Pflat P) := by rw [hFlat x,hPflatP]; exact (dist_join_tangential_zero _ _).symm
        _ ≤ ‖Pflat‖*dist x P := by
          change ‖Pflat x-Pflat P‖ ≤ ‖Pflat‖*‖x-P‖
          rw [←map_sub]
          exact Pflat.le_opNorm _
        _ ≤ Cp*dist x P := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
        _ < Cp*(c*R) := mul_lt_mul_of_pos_left (mem_ball.mp hx.1) hCp
        _ = R/(16*B) := by rw [←mul_assoc,hpc]; ring
        _ < R/(4*B) := by
          apply div_lt_div_of_pos_left hR (by positivity : 0 < 4*B)
          linarith only [hBp]
    have hLast : x (Fin.last m) ≤ dist x P := by
      have hh := PiLp.norm_apply_le (x-P) (Fin.last m)
      have he : |x (Fin.last m)| ≤ dist x P := by
        simpa only [Real.norm_eq_abs,PiLp.sub_apply,hPnormal,sub_zero,dist_eq_norm] using hh
      exact (le_abs_self _).trans he
    refine ⟨hTan,hx.2,?_⟩
    calc
      _ ≤ dist x P := hLast
      _ ≤ c*R := (mem_ball.mp hx.1).le
      _ ≤ (1/(16*B))*R := mul_le_mul_of_nonneg_right hcB hR.le
      _ = R/(16*B) := by ring
      _ ≤ R/(4*B) := by
        apply div_le_div_of_nonneg_left hR.le (by positivity : 0 < 4*B)
        linarith only [hBp]
  have hValue := hVertical W H hW f hf hfc hH z R M hR hM hCap
  have hAE : ∀ᵐ x ∂domainMeasure (m+1) Or,x ∈ Or →
      |vc x-f (Pflat x)| ≤ M*x (Fin.last m) := by
    filter_upwards [hvcAE.filter_mono (ae_mono (domainMeasure_le hSmall)),
      hValue.filter_mono (ae_mono (domainMeasure_le (show Or ⊆ HalfSpace.upper (m+1) from inter_subset_right)))]
      with x hx hv hxOr
    rw [hx,hFlat x]
    exact hv (hWindow x hxOr)
  have hLeft : ContinuousOn (fun x => |vc x-f (Pflat x)|) Or :=
    ((hvc.mono hSmall).sub (hf.continuous.comp Pflat.continuous).continuousOn).abs
  have hRight : ContinuousOn (fun x => M*x (Fin.last m)) Or :=
    continuousOn_const.mul (EuclideanSpace.proj (Fin.last m)).continuous.continuousOn
  exact actual_continuousOn_open_le_of_ae Or Or hOr Subset.rfl
    (fun x => |vc x-f (Pflat x)|) (fun x => M*x (Fin.last m)) hLeft hRight hAE

end WeightedCalderon.CriticalRegularity
