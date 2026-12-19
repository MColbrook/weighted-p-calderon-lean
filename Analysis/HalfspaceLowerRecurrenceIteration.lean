module

public import DyadicMeasureIteration
public import HalfspaceCompactStripMeasureDecay

/-! Genuine infinite lower-set iteration for the actual fixed-radius recurrence.
A positive normalized threshold precedes every radius, amplitude and native
state. The SAME actual lower-set measures form the sequence; no auxiliary
sequence, limiting set, convergence or desired positivity certificate is
supplied. The displayed recurrence interface is discharged by the separate
actual source theorem. No trace or finite ambient halfspace measure is used.
Codex AI; adapted from the genuine earlier normal upper
iteration and attributed real De Giorgi/finite-measure limit proofs.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_lower_recurrence_positivity_threshold {m : ℕ}
    (C t k0 k1 : ℝ) (hC : 0 < C) (ht : 1 < t) (hkk : k0 < k1) :
    ∃ η0 : ℝ,0 < η0 ∧
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))) (R μ : ℝ),0 < R → 0 < μ →
      ∀ N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ r ρ k h : ℝ,0 < r → r < ρ → ρ ≤ R → k0*μ ≤ h → h < k → k ≤ k1*μ →
        let a := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (ball P r ∩ {x | wkpBaseCoordinateCLM N x < h})
        let e := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (ball P ρ ∩ {x | wkpBaseCoordinateCLM N x < k});
        a ≤ (C*(R/(ρ-r))^2*(μ/(k-h))^2)^t*e^t) →
      ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R ∩ {x | wkpBaseCoordinateCLM N x < k1*μ}) ≤ η0 →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (R/2) →
        k0*μ ≤ wkpBaseCoordinateCLM N x := by
  let g : ℝ := 1/2
  let d : ℝ := k1-k0
  have hg : 0 < g := by norm_num [g]
  have hd : 0 < d := sub_pos.mpr hkk
  obtain ⟨η0,hη0,hIteration⟩ := exists_small_measure_iteration_threshold hC hg hd ht
  refine ⟨η0,hη0,?_⟩
  intro P R μ hR hμ N hDecay hsmall
  let ρ (j : ℕ) : ℝ := R/2+R*g/(2 : ℝ)^j
  let l (j : ℕ) : ℝ := μ*(k0+d/(2 : ℝ)^j)
  let Z : ℝ := ((2*R)^(m+1))⁻¹
  let Y (j : ℕ) : ℝ := Z*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
    (ball P (ρ j) ∩ {x | wkpBaseCoordinateCLM N x < l j})
  have hZ : 0 < Z := by dsimp only [Z];positivity
  have hρ0 : ρ 0=R := by simp [ρ,g];ring
  have hl0 : l 0=k1*μ := by simp [l,d];ring
  have hρr (j : ℕ) : R/2 < ρ j :=
    lt_add_of_pos_right _ (div_pos (mul_pos hR hg) (by positivity))
  have hρR (j : ℕ) : ρ j ≤ R := by
    have hp : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hh := div_le_self (mul_nonneg hR.le hg.le) hp
    dsimp only [ρ,g] at *
    linarith
  have hρgap (j : ℕ) : ρ j-ρ (j+1)=R*(g/(2 : ℝ)^(j+1)) := by
    dsimp only [ρ]
    rw [pow_succ]
    field_simp <;> ring
  have hratio (j : ℕ) : R/(ρ j-ρ (j+1))=1/(g/(2 : ℝ)^(j+1)) := by
    rw [hρgap]
    field_simp [hR.ne',hg.ne']
  have hlgap (j : ℕ) : l j-l (j+1)=μ*(d/(2 : ℝ)^(j+1)) := by
    dsimp only [l]
    rw [pow_succ]
    field_simp <;> ring
  have hμratio (j : ℕ) : μ/(l j-l (j+1))=1/(d/(2 : ℝ)^(j+1)) := by
    rw [hlgap]
    field_simp [hμ.ne',hd.ne']
  have hρlt (j : ℕ) : ρ (j+1) < ρ j :=
    sub_pos.mp ((hρgap j).symm ▸ mul_pos hR (div_pos hg (by positivity)))
  have hllt (j : ℕ) : l (j+1) < l j :=
    sub_pos.mp ((hlgap j).symm ▸ mul_pos hμ (div_pos hd (by positivity)))
  have hlLower (j : ℕ) : k0*μ ≤ l j := by
    dsimp only [l]
    have hp : 0 ≤ d/(2 : ℝ)^j := by positivity
    nlinarith only [mul_nonneg hμ.le hp]
  have hlUpper (j : ℕ) : l j ≤ k1*μ := by
    have hp : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_left (div_le_self hd.le hp) hμ.le
    dsimp only [l,d] at *
    linarith
  have hY (j : ℕ) : 0 ≤ Y j := by dsimp only [Y];positivity
  have hY0 : Y 0 ≤ η0 := by simpa only [Y,Z,hρ0,hl0] using hsmall
  have hstep (j : ℕ) : Y (j+1) ≤
      (C*(1+1/(g/(2 : ℝ)^(j+1))^2)/(d/(2 : ℝ)^(j+1))^2)^t*(Y j)^t := by
    have hh := hDecay (ρ (j+1)) (ρ j) (l j) (l (j+1))
      ((by positivity : 0 < R/2).trans (hρr _)) (hρlt j) (hρR j)
      (hlLower (j+1)) (hllt j) (hlUpper j)
    have hh' : Y (j+1) ≤
        (C*(1/(g/(2 : ℝ)^(j+1)))^2*(1/(d/(2 : ℝ)^(j+1)))^2)^t*(Y j)^t := by
      simpa only [Y,Z,hratio,hμratio] using hh
    have hCoeff :
        C*(1/(g/(2 : ℝ)^(j+1)))^2*(1/(d/(2 : ℝ)^(j+1)))^2 ≤
        C*(1+1/(g/(2 : ℝ)^(j+1))^2)/(d/(2 : ℝ)^(j+1))^2 := by
      calc
        _ = C*(1/(g/(2 : ℝ)^(j+1))^2)/(d/(2 : ℝ)^(j+1))^2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : 1/(g/(2 : ℝ)^(j+1))^2 ≤
            1+1/(g/(2 : ℝ)^(j+1))^2) hC.le) (sq_nonneg _)
    exact hh'.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hCoeff (by linarith)) (Real.rpow_nonneg (hY j) _))
  have hlim := hIteration Y hY hY0 hstep
  let E := ball P (R/2) ∩ {x | wkpBaseCoordinateCLM N x < k0*μ}
  have hEfin : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hle (j : ℕ) : Z*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real E ≤ Y j := by
    have hset : E ⊆ ball P (ρ j) ∩ {x | wkpBaseCoordinateCLM N x < l j} := by
      intro x hx
      exact ⟨ball_subset_ball (hρr j).le hx.1,hx.2.trans_le (hlLower j)⟩
    have hfin : domainMeasure (m+1) (HalfSpace.upper (m+1))
        (ball P (ρ j) ∩ {x | wkpBaseCoordinateCLM N x < l j}) ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono hset)) hZ.le
  have hEprod : Z*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real E=0 :=
    le_antisymm (ge_of_tendsto hlim (.of_forall hle)) (by positivity)
  have hEreal : (domainMeasure (m+1) (HalfSpace.upper (m+1))).real E=0 :=
    (mul_eq_zero.mp hEprod).resolve_left hZ.ne'
  have hEzero : domainMeasure (m+1) (HalfSpace.upper (m+1)) E=0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hEreal).resolve_right hEfin
  apply ae_iff.mpr
  have hbad : {x | ¬(x ∈ ball P (R/2) → k0*μ ≤ wkpBaseCoordinateCLM N x)}=E := by
    ext x
    simp only [mem_setOf_eq,not_imp,not_le,E,mem_inter_iff]
  rw [hbad]
  exact hEzero

end WeightedCalderon.CriticalRegularity
