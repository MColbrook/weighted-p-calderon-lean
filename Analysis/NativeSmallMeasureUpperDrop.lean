module

public import NativeBoundedBallMeasureDecay
public import DyadicMeasureIteration

/-!
# Actual small higher-level measure gives an interior upper drop

The genuine nested-ball measure recurrence is iterated on decreasing
radii and increasing positive levels. A small actual initial superlevel
measure forces zero actual terminal measure, hence a true almost-
everywhere upper bound on the smaller ball. All graph restrictions,
cutoffs, recurrence and convergence are derived. The scalar forcing is
retained in the outside threshold; no homogeneous-equation substitution
is made. Coefficients need match the uniform field only on the genuinely
tested positive superlevels.
Author: Codex AI; the geometric radii/levels and
terminal comparison follow PDEAtlas DeGiorgi.LocalBoundedness (Apache
2.0), using the newly proved actual inhomogeneous measure recurrence.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem exists_small_measure_upper_bound_on_balls {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ M r R k0 k1 : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hr : 0 < r) (hrR : r < R) (hk0 : 0 ≤ k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω],
      Ω ⊆ W → ∀ A B : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j, ‖B i j‖ ≤ Λ) → AEUniformlyElliptic B α →
      ∀ (f : DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω), IsInteriorWeakDivergenceSolution A f u →
      (∀ᵐ x ∂domainMeasure n Ω, ‖f x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n Ω, wkpBaseCoordinateCLM u x ≤ 1) →
      (∀ k : ℝ, k0 ≤ k → k ≤ k1 → ∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
        0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=B i j x) →
      ∀ z : EuclideanSpace ℝ (Fin n), ball z R ⊆ Ω →
      volume.real (ball z R ∩ {x | k0 < wkpBaseCoordinateCLM u x}) ≤ ε →
      ∀ᵐ x ∂volume.restrict (ball z r), wkpBaseCoordinateCLM u x ≤ k1 := by
  have hqtop := (hq.trans_lt ENNReal.coe_lt_top).ne
  obtain ⟨C,hC,hball⟩ := exists_uniform_bounded_ball_superlevel_measure_decay hWb hq2.le hqtop hq hα hΛ hM
  let t := q.toReal/2
  have hqr : (2 : ℝ) < q.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).mpr hq2
  have ht : 1 < t := by dsimp only [t]; linarith
  let g := R-r
  let d := k1-k0
  have hg : 0 < g := sub_pos.mpr hrR
  have hd : 0 < d := sub_pos.mpr hkk
  obtain ⟨ε,hε,hIteration⟩ := exists_small_measure_iteration_threshold hC hg hd ht
  refine ⟨ε,hε,?_⟩
  intro Ω hΩ hΩW A B hBnorm hBell f u hu hf hupper hmatch z hz hsmall
  let ρ (j : ℕ) := r+g/(2 : ℝ)^j
  let l (j : ℕ) := k1-d/(2 : ℝ)^j
  let Y (j : ℕ) := volume.real (ball z (ρ j) ∩ {x | l j < wkpBaseCoordinateCLM u x})
  have hρ0 : ρ 0=R := by simp [ρ,g]
  have hl0 : l 0=k0 := by simp [l,d]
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
  have hlgap (j : ℕ) : l (j+1)-l j=d/(2 : ℝ)^(j+1) := by
    dsimp only [l]
    rw [pow_succ]
    field_simp
    ring
  have hρlt (j : ℕ) : ρ (j+1) < ρ j :=
    sub_pos.mp ((hρgap j).symm ▸ div_pos hg (by positivity))
  have hllt (j : ℕ) : l j < l (j+1) :=
    sub_pos.mp ((hlgap j).symm ▸ div_pos hd (by positivity))
  have hlLower (j : ℕ) : k0 ≤ l j := by
    have hp : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hh := div_le_self hd.le hp
    dsimp only [l,d] at *
    linarith
  have hlUpper (j : ℕ) : l j ≤ k1 := by
    dsimp only [l]
    linarith [div_nonneg hd.le (by positivity : 0 ≤ (2 : ℝ)^j)]
  have hY (j : ℕ) : 0 ≤ Y j := measureReal_nonneg
  have hY0 : Y 0 ≤ ε := by simpa only [Y,hρ0,hl0] using hsmall
  have hstep (j : ℕ) : Y (j+1) ≤
      (C*(1+1/(g/(2 : ℝ)^(j+1))^2)/(d/(2 : ℝ)^(j+1))^2)^t*(Y j)^t := by
    have hh := hball Ω hΩW A B hBnorm hBell f u hu hf hupper z (ρ (j+1)) (ρ j) (l j) (l (j+1))
      (hr.trans (hρr _)) (hρlt j) ((ball_subset_ball (hρR j)).trans hz)
      (hk0.trans (hlLower j)) (hllt j) ((hlUpper j).trans hk1)
      (hmatch (l j) (hlLower j) (hlUpper j))
    simpa only [Y,t,hρgap,hlgap] using hh
  have hlim := hIteration Y hY hY0 hstep
  let E := ball z r ∩ {x | k1 < wkpBaseCoordinateCLM u x}
  have hEball : E ⊆ ball z r := inter_subset_left
  have hEfin : volume E ≠ ⊤ := ((measure_mono hEball).trans_lt measure_ball_lt_top).ne
  have hle (j : ℕ) : volume.real E ≤ Y j := by
    have hset : E ⊆ ball z (ρ j) ∩ {x | l j < wkpBaseCoordinateCLM u x} := by
      intro x hx
      exact ⟨ball_subset_ball (hρr j).le hx.1,(hlUpper j).trans_lt hx.2⟩
    have hfin : volume (ball z (ρ j) ∩ {x | l j < wkpBaseCoordinateCLM u x}) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact ENNReal.toReal_mono hfin (measure_mono hset)
  have hEreal : volume.real E=0 :=
    le_antisymm (ge_of_tendsto hlim (.of_forall hle)) measureReal_nonneg
  have hEzero : volume E=0 := ((ENNReal.toReal_eq_zero_iff (volume E)).mp hEreal).resolve_right hEfin
  apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
  apply ae_iff.mpr
  have hbad : {x | ¬(x ∈ ball z r → wkpBaseCoordinateCLM u x ≤ k1)} = E := by
    ext x
    simp only [mem_setOf_eq,not_imp,not_le,E,mem_inter_iff]
  rw [hbad]
  exact hEzero


end WeightedCalderon.CriticalRegularity
