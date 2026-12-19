module

public import HalfspaceNormalSobolev
public import LpSuperlevelMeasure

/-! Actual higher-superlevel heights for the no-trace normal H1 state.
Only the displayed set has finite measure; the whole halfspace does
not. Genuine scalar Lq classes and the literal positive-part cutoff
give the true height/measure bound. This extends the attributed earlier
LpSuperlevelMeasure proof without its unnecessary ambient finite-
measure assumption. No tail estimate, normal trace or continuity is
supplied. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem height_sq_mul_finite_set_measure_rpow_le_eLpNorm_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {q : ENNReal} (hq2 : 2≤q) (hqtop : q≠⊤)
    (g : X → ℝ) (hg : MemLp g q μ) (E : Set X) (hE : MeasurableSet E)
    (hμE : μ E≠∞) (b : ℝ) (hb : 0 < b)
    (hbound : ∀ᵐ x ∂μ,x ∈ E → b≤‖g x‖) :
    b^2*μ.real E^(2/q.toReal)≤(eLpNorm g q μ).toReal^2 := by
  classical
  letI : Fact (1≤q) := ⟨le_trans (by norm_num : (1 : ENNReal)≤2) hq2⟩
  have hq0 : q≠0 := ne_of_gt ((by norm_num : (0 : ENNReal)<2).trans_le hq2)
  let G : Lp ℝ q μ := hg.toLp g
  let H : Lp ℝ q μ := indicatorConstLp q hE hμE b
  have hH : (H : X → ℝ)=ᵐ[μ] E.indicator (fun _ => b) := indicatorConstLp_coeFn
  have hnorm : ‖H‖≤‖G‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hH,hg.coeFn_toLp,hbound] with x hx hgx hbnd
    rw [hx,hgx]
    by_cases hxe : x ∈ E
    · rw [indicator_of_mem hxe,Real.norm_eq_abs,abs_of_pos hb]
      exact hbnd hxe
    · rw [indicator_of_notMem hxe,norm_zero]
      exact norm_nonneg _
  have hnormH : ‖H‖=b*μ.real E^(1/q.toReal) := by
    rw [norm_indicatorConstLp hq0 hqtop]
    simp only [Real.norm_eq_abs,abs_of_pos hb,one_div]
  have hnormG : ‖G‖=(eLpNorm g q μ).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hg.coeFn_toLp]
  have hs := pow_le_pow_left₀ (norm_nonneg H) hnorm 2
  rw [hnormH,hnormG,mul_pow] at hs
  have hp : (μ.real E^(1/q.toReal))^2=μ.real E^(2/q.toReal) := by
    have hh := Real.rpow_mul_natCast (show 0≤μ.real E from measureReal_nonneg) (1/q.toReal) 2
    norm_num only [Nat.cast_ofNat] at hh
    rw [← hh]
    congr 1
    ring
  rwa [hp] at hs

theorem halfspace_H1_upper_tail_measure_height_bound {m : ℕ}
    {q : ENNReal} (hq2 : 2≤q) (hqtop : q≠⊤)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (k h : ℝ) (hk : 0≤k) (hkh : k<h)
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : MeasurableSet O)
    (hμO : domainMeasure (m+1) (HalfSpace.upper (m+1)) O≠∞)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hone : ∀ x ∈ O,η.toFun x=1)
    (hmem : MemLp (wkpBaseCoordinateCLM (cutoffCLM η (halfspaceUpperTailState k hk U))) q
      (domainMeasure (m+1) (HalfSpace.upper (m+1)))) :
    (h-k)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (O ∩ {x | h<wkpBaseCoordinateCLM U x})^(2/q.toReal)≤
      (eLpNorm (wkpBaseCoordinateCLM (cutoffCLM η (halfspaceUpperTailState k hk U))) q
        (domainMeasure (m+1) (HalfSpace.upper (m+1)))).toReal^2 := by
  let T := halfspaceUpperTailState k hk U
  have hE : MeasurableSet (O ∩ {x | h<wkpBaseCoordinateCLM U x}) :=
    hO.inter (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  apply height_sq_mul_finite_set_measure_rpow_le_eLpNorm_sq
    (domainMeasure (m+1) (HalfSpace.upper (m+1))) hq2 hqtop _ hmem _ hE
    (ne_top_of_le_ne_top hμO (measure_mono inter_subset_left)) (h-k) (sub_pos.mpr hkh)
  filter_upwards [cutoffCLM_base_apply_ae η T,halfspaceUpperTailState_base_ae k hk U]
    with x hx ht hxo
  change wkpBaseCoordinateCLM T x=max (wkpBaseCoordinateCLM U x-k) 0 at ht
  change wkpBaseCoordinateCLM (cutoffCLM η T) x=η.toFun x*wkpBaseCoordinateCLM T x at hx
  rw [hx,ht,hone x hxo.1,one_mul,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ 0)]
  exact (sub_le_sub_right hxo.2.le k).trans (le_max_left _ _)

end WeightedCalderon.CriticalRegularity
