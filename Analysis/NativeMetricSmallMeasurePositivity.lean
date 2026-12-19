module

public import NativeMetricNegativeBallDecay
public import DyadicMeasureIteration

/-!
# Actual small lower-set measure gives a genuine positive interior bound

The true doubly truncated negative-state recurrence is iterated on
shrinking balls and decreasing positive levels. A small actual lower-set
measure yields zero terminal bad-set measure and a genuine positive
native state bound. All cutoffs, restrictions, native equations, Sobolev
classes and recurrences have already been constructed from the true weak
PDE. No global positive lower eigenvalue of the original field is used.
Matrix-load adaptation of the attributed scalar source: Codex AI; reuse the proved genuine dyadic
measure iteration and negative-strip metric energy chain.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem exists_small_lower_measure_metric_positive_bound_on_balls {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ M r R θ k0 k1 : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hr : 0 < r) (hrR : r < R) (hθk : θ < k0) (hk0 : -1 ≤ k0)
    (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ η0 : ℝ, 0 < η0 ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω],
      Ω ⊆ W → ∀ A D : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j, ‖A i j‖ ≤ Λ) → AEUniformlyElliptic D α →
      AESymmetricCoefficient A → AEPositiveSemidefiniteCoefficient A →
      ∀ (G : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω),
      (∀ w : H10SpaceOn n Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
          -nativeMatrixBilinear A G (fun i => derivCoordCLM i w)) →
      (∀ i,∀ᵐ x ∂domainMeasure n Ω, ‖G i x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n Ω, -1 ≤ wkpBaseCoordinateCLM u x) →
      (∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
        0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x → A i j x=D i j x) →
      ∀ z : EuclideanSpace ℝ (Fin n), ball z R ⊆ Ω →
      volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) ≤ η0 →
      ∀ᵐ x ∂volume.restrict (ball z r), k0 ≤ wkpBaseCoordinateCLM u x := by
  have hqtop := (hq.trans_lt ENNReal.coe_lt_top).ne
  obtain ⟨C,hC,hball⟩ := exists_uniform_metric_negative_ball_measure_decay hWb hq2.le hqtop hq hα hΛ hM
  let t := q.toReal/2
  have hqr : (2 : ℝ) < q.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).mpr hq2
  have ht : 1 < t := by dsimp only [t]; linarith
  let g := R-r
  let d := k1-k0
  have hg : 0 < g := sub_pos.mpr hrR
  have hd : 0 < d := sub_pos.mpr hkk
  obtain ⟨η0,hη0,hIteration⟩ := exists_small_measure_iteration_threshold hC hg hd ht
  refine ⟨η0,hη0,?_⟩
  intro Ω hΩ hΩW A D hAnorm hDell hs hApos G u hu hf hlower hmatch z hz hsmall
  let ρ (j : ℕ) := r+g/(2 : ℝ)^j
  let l (j : ℕ) := k0+d/(2 : ℝ)^j
  let Y (j : ℕ) := volume.real (ball z (ρ j) ∩ {x | wkpBaseCoordinateCLM u x < l j})
  have hρ0 : ρ 0=R := by simp [ρ,g]
  have hl0 : l 0=k1 := by simp [l,d]
  have hρr (j : ℕ) : r < ρ j := lt_add_of_pos_right r (div_pos hg (by positivity))
  have hρR (j : ℕ) : ρ j ≤ R := by
    have hp : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hh := div_le_self hg.le hp
    dsimp only [ρ,g] at *
    linarith
  have hρgap (j : ℕ) : ρ j-ρ (j+1)=g/(2 : ℝ)^(j+1) := by
    dsimp only [ρ]
    rw [pow_succ]
    field_simp
    ring
  have hlgap (j : ℕ) : l j-l (j+1)=d/(2 : ℝ)^(j+1) := by
    dsimp only [l]
    rw [pow_succ]
    field_simp
    ring
  have hρlt (j : ℕ) : ρ (j+1) < ρ j :=
    sub_pos.mp ((hρgap j).symm ▸ div_pos hg (by positivity))
  have hllt (j : ℕ) : l (j+1) < l j :=
    sub_pos.mp ((hlgap j).symm ▸ div_pos hd (by positivity))
  have hlLower (j : ℕ) : k0 ≤ l j := by
    dsimp only [l]
    linarith [div_nonneg hd.le (by positivity : 0 ≤ (2 : ℝ)^j)]
  have hlUpper (j : ℕ) : l j ≤ k1 := by
    have hp : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hh := div_le_self hd.le hp
    dsimp only [l,d] at *
    linarith
  have hY (j : ℕ) : 0 ≤ Y j := measureReal_nonneg
  have hY0 : Y 0 ≤ η0 := by simpa only [Y,hρ0,hl0] using hsmall
  have hstep (j : ℕ) : Y (j+1) ≤
      (C*(1+1/(g/(2 : ℝ)^(j+1))^2)/(d/(2 : ℝ)^(j+1))^2)^t*(Y j)^t := by
    have hh := hball Ω hΩW A D hAnorm hDell hs hApos G u hu hf hlower z (ρ (j+1)) (ρ j) θ (l (j+1)) (l j)
      (hr.trans (hρr _)) (hρlt j) ((ball_subset_ball (hρR j)).trans hz)
      (hθk.trans_le (hlLower _)) (hllt j) (hk0.trans (hlLower j)) ((hlUpper j).trans hk1) hmatch
    simpa only [Y,t,hρgap,hlgap] using hh
  have hlim := hIteration Y hY hY0 hstep
  let E := ball z r ∩ {x | wkpBaseCoordinateCLM u x < k0}
  have hEball : E ⊆ ball z r := inter_subset_left
  have hEfin : volume E ≠ ⊤ := ((measure_mono hEball).trans_lt measure_ball_lt_top).ne
  have hle (j : ℕ) : volume.real E ≤ Y j := by
    have hset : E ⊆ ball z (ρ j) ∩ {x | wkpBaseCoordinateCLM u x < l j} := by
      intro x hx
      exact ⟨ball_subset_ball (hρr j).le hx.1,hx.2.trans_le (hlLower j)⟩
    have hfin : volume (ball z (ρ j) ∩ {x | wkpBaseCoordinateCLM u x < l j}) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact ENNReal.toReal_mono hfin (measure_mono hset)
  have hEreal : volume.real E=0 :=
    le_antisymm (ge_of_tendsto hlim (.of_forall hle)) measureReal_nonneg
  have hEzero : volume E=0 := ((ENNReal.toReal_eq_zero_iff (volume E)).mp hEreal).resolve_right hEfin
  apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
  apply ae_iff.mpr
  have hbad : {x | ¬(x ∈ ball z r → k0 ≤ wkpBaseCoordinateCLM u x)} = E := by
    ext x
    simp only [mem_setOf_eq,not_imp,not_le,E,mem_inter_iff]
  rw [hbad]
  exact hEzero


end WeightedCalderon.CriticalRegularity
