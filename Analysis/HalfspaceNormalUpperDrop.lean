module

public import HalfspaceNormalMeasureDecay
public import DyadicMeasureIteration
public import HalfspaceNormalBallDecay

/-! Actual radius-uniform small-measure drop for the true no-trace H1 normal law.
Genuine nested half-balls, smooth cutoffs, actual higher-level measure
recurrences and the real superlinear iteration construct one positive
normalized threshold BEFORE every outer radius and unknown/cap.
No recurrence or desired estimate is assumed. The actual scalar load
M/R, finite-ball measures and boundary centers are retained; there is no
normal trace or reflected PDE premise. Reuse attributed actual ball
recurrence and pinned De Giorgi iteration. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_small_measure_upper_drop {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (α Λ M : ℝ) (hα : 0<α) (hΛ : 0≤Λ) (hM : 0≤M)
    (k0 k1 : ℝ) (hk0 : 0≤k0) (hkk : k0<k1) (hk1 : k1≤1) :
    ∃ δ : ℝ,0<δ ∧
      ∀ P : EuclideanSpace ℝ (Fin (m+1)),P∈HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0<R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ : ℝ),
      0<σ →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
        wkpBaseCoordinateCLM U x≤1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P R → k0<wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i,ξ i*ξ i)≤∑ i,∑ j,A i j x*ξ j*ξ i) →
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P R → k0<wkpBaseCoordinateCLM U x → ‖A i j x‖≤Λ*σ) →
      (∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P R → k0<wkpBaseCoordinateCLM U x → ‖F j x‖≤(M/R)*σ) →
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V)=
            -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) →
      ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R∩{x | k0<wkpBaseCoordinateCLM U x})≤δ →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P (R/2) →
        wkpBaseCoordinateCLM U x≤k1 := by
  have hqtop := (hq.trans_lt ENNReal.coe_lt_top).ne
  obtain ⟨C,hC,hball⟩ := exists_halfspace_normal_ball_measure_decay (m := m)
    hq2.le hq hqtop α Λ M hα hΛ hM
  let t : ℝ := q.toReal/2
  have hqr : (2 : ℝ)<q.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).mpr hq2
  have ht : 1<t := by dsimp only [t];linarith
  let g : ℝ := 1/2
  let d : ℝ := k1-k0
  have hg : 0<g := by norm_num [g]
  have hd : 0<d := sub_pos.mpr hkk
  obtain ⟨δ,hδ,hIteration⟩ := exists_small_measure_iteration_threshold hC hg hd ht
  refine ⟨δ,hδ,?_⟩
  intro P hP R hR A F U σ hσ hupper hEll hAnorm hF hEq hsmall
  let ρ (j : ℕ) : ℝ := R/2+R*g/(2 : ℝ)^j
  let l (j : ℕ) : ℝ := k1-d/(2 : ℝ)^j
  let N : ℝ := ((2*R)^(m+1))⁻¹
  let Y (j : ℕ) : ℝ := N*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
    (ball P (ρ j)∩{x | l j<wkpBaseCoordinateCLM U x})
  have hN : 0<N := by dsimp only [N];positivity
  have hρ0 : ρ 0=R := by simp [ρ,g];ring
  have hl0 : l 0=k0 := by simp [l,d]
  have hρr (j : ℕ) : R/2<ρ j :=
    lt_add_of_pos_right _ (div_pos (mul_pos hR hg) (by positivity))
  have hρR (j : ℕ) : ρ j≤R := by
    have hp : (1 : ℝ)≤2^j := one_le_pow₀ (by norm_num)
    have hh := div_le_self (mul_nonneg hR.le hg.le) hp
    dsimp only [ρ,g] at *
    linarith
  have hρgap (j : ℕ) : ρ j-ρ (j+1)=R*(g/(2 : ℝ)^(j+1)) := by
    dsimp only [ρ]
    rw [pow_succ]
    field_simp
    ring
  have hratio (j : ℕ) : R/(ρ j-ρ (j+1))=1/(g/(2 : ℝ)^(j+1)) := by
    rw [hρgap]
    field_simp [hR.ne',hg.ne']
  have hlgap (j : ℕ) : l (j+1)-l j=d/(2 : ℝ)^(j+1) := by
    dsimp only [l]
    rw [pow_succ]
    field_simp
    ring
  have hρlt (j : ℕ) : ρ (j+1)<ρ j :=
    sub_pos.mp ((hρgap j).symm ▸ mul_pos hR (div_pos hg (by positivity)))
  have hllt (j : ℕ) : l j<l (j+1) :=
    sub_pos.mp ((hlgap j).symm ▸ div_pos hd (by positivity))
  have hlLower (j : ℕ) : k0≤l j := by
    have hp : (1 : ℝ)≤2^j := one_le_pow₀ (by norm_num)
    have hh := div_le_self hd.le hp
    dsimp only [l,d] at *
    linarith
  have hlUpper (j : ℕ) : l j≤k1 := by
    dsimp only [l]
    linarith [div_nonneg hd.le (by positivity : 0≤(2 : ℝ)^j)]
  have hY (j : ℕ) : 0≤Y j := by dsimp only [Y];positivity
  have hY0 : Y 0≤δ := by simpa only [Y,N,hρ0,hl0] using hsmall
  have hstep (j : ℕ) : Y (j+1)≤
      (C*(1+1/(g/(2 : ℝ)^(j+1))^2)/(d/(2 : ℝ)^(j+1))^2)^t*(Y j)^t := by
    have hh := hball P hP R hR A F U σ k0 hσ hk0 hupper hEll hAnorm hF hEq
      (ρ (j+1)) (ρ j) (l j) (l (j+1))
      ((by positivity : 0<R/2).trans (hρr _)) (hρlt j) (hρR j)
      (hlLower j) (hllt j) ((hlUpper (j+1)).trans hk1)
    simpa only [Y,N,t,hratio,hlgap,one_div_pow] using hh
  have hlim := hIteration Y hY hY0 hstep
  let E := ball P (R/2)∩{x | k1<wkpBaseCoordinateCLM U x}
  have hEfin : domainMeasure (m+1) (HalfSpace.upper (m+1)) E≠∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hle (j : ℕ) : N*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real E≤Y j := by
    have hset : E⊆ball P (ρ j)∩{x | l j<wkpBaseCoordinateCLM U x} := by
      intro x hx
      exact ⟨ball_subset_ball (hρr j).le hx.1,(hlUpper j).trans_lt hx.2⟩
    have hfin : domainMeasure (m+1) (HalfSpace.upper (m+1))
        (ball P (ρ j)∩{x | l j<wkpBaseCoordinateCLM U x})≠∞ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono hset)) hN.le
  have hEprod : N*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real E=0 :=
    le_antisymm (ge_of_tendsto hlim (.of_forall hle)) (by positivity)
  have hEreal : (domainMeasure (m+1) (HalfSpace.upper (m+1))).real E=0 :=
    (mul_eq_zero.mp hEprod).resolve_left hN.ne'
  have hEzero : domainMeasure (m+1) (HalfSpace.upper (m+1)) E=0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hEreal).resolve_right hEfin
  apply ae_iff.mpr
  have hbad : {x | ¬(x∈ball P (R/2) → wkpBaseCoordinateCLM U x≤k1)}=E := by
    ext x
    simp only [mem_setOf_eq,not_imp,not_le,E,mem_inter_iff]
  rw [hbad]
  exact hEzero

end WeightedCalderon.CriticalRegularity
