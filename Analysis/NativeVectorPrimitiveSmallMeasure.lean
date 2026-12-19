module

public import NativeVectorPrimitiveBallDecay
public import FourthDyadicMeasureIteration

/-!
# Actual primitive PDE small lower measure implies an interior lower bound

The genuine original weak equation and bounded H1 flux primitives produce
the inverse-fourth-gap lower-set recurrence. Actual decreasing levels
and radii satisfy the proved 64^j iteration; the constructed positive
initial threshold forces the literal terminal bad set to have measure
zero. No matrix upper bound, recurrence, positivity or regularity
certificate is supplied. The actual scalar forcing is retained.
Reuse: preceding native small-set positivity proof, with its exact
measure-zero argument, and pinned nonlinear sequence iteration.
New singular primitive application: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_vector_primitive_small_lower_measure_positive_bound_on_balls {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Cp M B r R k0 k1 : ℝ} (hα : 0 < α) (hCp : 0 ≤ Cp) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hr : 0 < r) (hrR : r < R) (hk0 : -1 ≤ k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ η0 : ℝ,0 < η0 ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω],
      Ω ⊆ W → ∀ A : Fin n → Fin n → DerivLp n ∞ Ω,AEUniformlyElliptic A α →
      ∀ (F : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω),
      (∀ v : H10SpaceOn n Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      (∀ j,∀ᵐ x ∂domainMeasure n Ω,‖F j x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n Ω,-1 ≤ wkpBaseCoordinateCLM u x) →
      ∀ (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n),‖β‖ ≤ B →
      (∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
        wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i)) →
      (∀ i,∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM (H i) x‖ ≤ Cp) →
      ∀ z : EuclideanSpace ℝ (Fin n),ball z R ⊆ Ω →
      volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) ≤ η0 →
      ∀ᵐ x ∂volume.restrict (ball z r),k0 ≤ wkpBaseCoordinateCLM u x := by
  have hqtop := (hq.trans_lt ENNReal.coe_lt_top).ne
  obtain ⟨C,hC,hball⟩ := exists_uniform_vector_primitive_negative_ball_measure_decay hWb hq2.le hqtop hq hα hCp hM hB
  let t := q.toReal/2
  have hqr : (2 : ℝ) < q.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).mpr hq2
  have ht : 1 < t := by dsimp only [t]; linarith
  let g := R-r
  let d := k1-k0
  have hg : 0 < g := sub_pos.mpr hrR
  have hd : 0 < d := sub_pos.mpr hkk
  obtain ⟨η0,hη0,hIteration⟩ := exists_small_measure_fourth_gap_iteration_threshold hC hg hd ht
  refine ⟨η0,hη0,?_⟩
  intro Ω hΩ hΩW A hA F u hu hf hlower H β k hβ hRow hH z hz hsmall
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
      (C*(1+1/(g/(2 : ℝ)^(j+1))^4)/(d/(2 : ℝ)^(j+1))^2)^t*(Y j)^t := by
    have hh := hball Ω hΩW A hA F u hu hf hlower H β k hβ hRow hH z (ρ (j+1)) (ρ j) (l (j+1)) (l j)
      (hr.trans (hρr _)) (hρlt j) ((ball_subset_ball (hρR j)).trans hz)
      (hllt j) (hk0.trans (hlLower j)) ((hlUpper j).trans hk1)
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
