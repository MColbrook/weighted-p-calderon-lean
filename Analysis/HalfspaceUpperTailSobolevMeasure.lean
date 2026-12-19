module

public import HalfspaceNormalHeight

/-! Function/weak-graph Sobolev and height calculus for actual halfspace H1
upper tails. A displayed gradient inequality is converted to the literal
normalized higher-level measure bound. This is a generic implication,
not a PDE solver or an assumed source estimate: downstream source callers
derive its gradient input from their genuine H10 weak tests.
No reflected PDE, H10 unknown, trace or continuity is required.
Reuse the attributed, checked actual even-function extension Sobolev,
finite-set Lq height and real-power measure conversion.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling SobolevSpace.GraphSpace.DifferenceQuotient
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_H1_tail_measure_decay_of_gradient_bound {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (hqtop : q ≠ ∞) :
    ∃ Cs : ℝ,0 < Cs ∧
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      ∀ (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E),
      domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞ → E ⊆ ball P R →
      ∀ (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
        (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      tsupport η.toFun ⊆ E →
      ∀ D : ℝ,0 ≤ D →
      ‖wkpGradientCLM (cutoffCLM η (halfspaceUpperTailState k hk U))‖^2 ≤
        D*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (E ∩ {x | k < wkpBaseCoordinateCLM U x}) →
      ∀ h : ℝ,k < h →
      ∀ (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : MeasurableSet O),
      O ⊆ E → (∀ x ∈ O,η.toFun x=1) →
      let a := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (O ∩ {x | h < wkpBaseCoordinateCLM U x})
      let e := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k < wkpBaseCoordinateCLM U x})
      a ≤ (Cs^2*(2*R)^2*D/(h-k)^2)^(q.toReal/2)*e^(q.toReal/2) := by
  obtain ⟨Cs,hCs,hSob⟩ := exists_halfspace_supported_H1_scaled_sobolev (n := m+1) hq2 hq
  refine ⟨Cs,hCs,?_⟩
  intro P hP R hR E hE hμE hEball U k hk η hηE D hD hgrad h hkh O hO hOE hone a e
  let T := halfspaceUpperTailState k hk U
  have hz : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ ball P R → wkpBaseCoordinateCLM (cutoffCLM η T) x=0 := by
    filter_upwards [cutoffCLM_base_apply_ae η T] with x hx hxb
    have he : η.toFun x=0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hxb (hEball (hηE hs)))
    change wkpBaseCoordinateCLM (cutoffCLM η T) x=η.toFun x*wkpBaseCoordinateCLM T x at hx
    rw [hx,he,zero_mul]
  obtain ⟨hm,hs⟩ := hSob P hP R hR (cutoffCLM η T) hz
  have hheight := halfspace_H1_upper_tail_measure_height_bound hq2 hqtop U k h hk hkh
    O hO (ne_top_of_le_ne_top hμE (measure_mono hOE)) η hone hm
  have hs2 := pow_le_pow_left₀
    (mul_nonneg (normFactor_pos (n := m+1) (by positivity : 0 < 2*R) q).le
      ENNReal.toReal_nonneg) hs 2
  have hSob2 : (normFactor (m+1) (2*R) q)^2*
      (eLpNorm (wkpBaseCoordinateCLM (cutoffCLM η T)) q
        (domainMeasure (m+1) (HalfSpace.upper (m+1)))).toReal^2 ≤
      Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2*
        ‖wkpGradientCLM (cutoffCLM η T)‖^2 := by
    convert! hs2 using 1 <;> ring
  have hheight2 := mul_le_mul_of_nonneg_left hheight
    (sq_nonneg (normFactor (m+1) (2*R) q))
  have hg := mul_le_mul_of_nonneg_left hgrad
    (by positivity : 0 ≤ Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2)
  have hup := hheight2.trans (hSob2.trans hg)
  have hfactor := ball_normFactor_sq_mul_measure (m+1) (by positivity : 0 < 2*R) q
    ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (O ∩ {x | h < wkpBaseCoordinateCLM U x})) measureReal_nonneg
  have hlhs : (normFactor (m+1) (2*R) q)^2*
      ((h-k)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (O ∩ {x | h < wkpBaseCoordinateCLM U x})^(2/q.toReal)) =
      (h-k)^2*a^(2/q.toReal) := by
    dsimp only [a]
    rw [← hfactor]
    ring
  rw [hlhs,ball_normFactor_sq_two (m+1) (by positivity : 0 < 2*R)] at hup
  have hbound : (h-k)^2*a^(2/q.toReal) ≤ (Cs^2*(2*R)^2*D)*e := by
    convert! hup using 1 <;> dsimp only [e] <;> ring
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0 : ENNReal) < 2).trans_le hq2)
  exact superlinear_measure_bound_of_height_rpow
    (by dsimp only [a];positivity) (by dsimp only [e];positivity)
    (by positivity : 0 ≤ Cs^2*(2*R)^2*D) (sub_pos.mpr hkh)
    (ENNReal.toReal_pos hq0 hqtop) hbound

end WeightedCalderon.CriticalRegularity
