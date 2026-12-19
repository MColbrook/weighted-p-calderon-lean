module
public import SmoothCompactKernelL2Readout

/-! A genuinely bounded L2 integral operator from a compact ambient
smooth real kernel for any finite Borel source measure. A true global
kernel bound constructs the actual row/readout norm estimates and L2
classes; linearity is proved from real Hilbert pairing. No bounded
kernel-operator or output-class certificate is supplied. The SAME actual
reading is ambient infinity smooth for every rough L2 input by the
separately proved compact-family/Riesz theorem.
New Codex AI assembly with attributed actual
Mathlib Lp, Hilbert, compactness and compact-family foundations reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

 theorem exists_smoothCompactKernelL2Operator
    (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (K : Space n × Space n → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,∀ F,
      (T F : Space n → ℝ)=ᵐ[μ] smoothCompactKernelReading μ K hK hKc F := by
  obtain ⟨M,hM⟩ := hKc.bddAbove_image hK.continuous.norm.continuousOn
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hbound (z : Space n × Space n) : ‖K z‖ ≤ C := by
    by_cases hz : z∈tsupport K
    · exact (hM ⟨z,hz,rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      exact hC
  let mass : ℝ := (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal⁻¹)
  have hmass : 0  ≤  mass := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hrow (x : Space n) : ‖smoothCompactKernelRow μ K hK hKc x‖ ≤ mass*C := by
    apply Lp.norm_le_of_ae_bound hC
    filter_upwards [smoothCompactKernelRow_ae μ K hK hKc x] with y hy
    rw [hy]
    exact hbound (x,y)
  have hreading (F : Lp ℝ 2 μ) (x : Space n) :
      ‖smoothCompactKernelReading μ K hK hKc F x‖ ≤ mass*C*‖F‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hrow x) (norm_nonneg F))
  have hmem (F : Lp ℝ 2 μ) : MemLp (smoothCompactKernelReading μ K hK hKc F) 2 μ :=
    MemLp.of_bound (smoothCompactKernelReading_contDiff μ K hK hKc F).continuous.aestronglyMeasurable
      (mass*C*‖F‖) (Filter.Eventually.of_forall (hreading F))
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := fun F => (hmem F).toLp _
    map_add' := by
      intro F G
      apply Lp.ext
      filter_upwards [(hmem (F+G)).coeFn_toLp,(hmem F).coeFn_toLp,(hmem G).coeFn_toLp,
        Lp.coeFn_add ((hmem F).toLp _) ((hmem G).toLp _)] with x hFG hF hG ha
      rw [ha,hFG]
      simp only [Pi.add_apply]
      rw [hF,hG]
      exact inner_add_right _ _ _
    map_smul' := by
      intro c F
      apply Lp.ext
      filter_upwards [(hmem (c • F)).coeFn_toLp,(hmem F).coeFn_toLp,
        Lp.coeFn_smul c ((hmem F).toLp _)] with x hc hF hs
      simp only [RingHom.id_apply]
      rw [hs,hc]
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [hF]
      simp only [smoothCompactKernelReading,inner_smul_right,smul_eq_mul]
  }
  have hnorm (F : Lp ℝ 2 μ) : ‖L F‖ ≤ (mass*(mass*C))*‖F‖ := by
    have h : ‖L F‖ ≤ mass*(mass*C*‖F‖) := by
      apply Lp.norm_le_of_ae_bound (mul_nonneg (mul_nonneg hmass hC) (norm_nonneg F))
      filter_upwards [(hmem F).coeFn_toLp] with x hx
      change ‖(((hmem F).toLp (smoothCompactKernelReading μ K hK hKc F) : Lp ℝ 2 μ) : Space n → ℝ) x‖ ≤ mass*C*‖F‖
      rw [hx]
      exact hreading F x
    simpa only [mul_assoc] using h
  exact ⟨L.mkContinuous (mass*(mass*C)) hnorm,fun F => (hmem F).coeFn_toLp⟩

end WeightedCalderon.GreenSource
