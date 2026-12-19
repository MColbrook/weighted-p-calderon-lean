module
public import CappedExponentialCoefficient
public import CappedRelativeLevelCoefficient

/-! Common exponential and relative clipped matrix worlds from ONLY a true local
log-value bound on the actual domain V. No common ambient extension budget is
required. Constants precede every coefficient and every open domain.
Codex AI; direct attributed adaptation of LogBudgetUniformExponentialCoefficient,
actual boundedScalarLpMultiplier and pinned PDEAtlas/Mathlib matrix proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open WeightedCalderon.LpMultiplier
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem exists_local_log_budget_uniform_exponential_weighted_matrix
    {n : ℕ} (J0 : ℝ) :
    ∃ g0 g1 : ℝ,0 < g0 ∧ 0 < g1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),Continuous b →
      ∀ {V : Set (EuclideanSpace ℝ (Fin n))},IsOpen V →
      (∀ x ∈ V,|b x| ≤ J0) →
      ∀ α Λ : ℝ,0 < α → 0 ≤ Λ →
      ∀ B : Fin n → Fin n → DerivLp n ∞ V,
      (∀ i j,‖B i j‖ ≤ Λ) → AEUniformlyElliptic B α →
      ∃ C : Fin n → Fin n → DerivLp n ∞ V,
        (∀ i j,(C i j : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n V] fun x => Real.exp (b x)*B i j x) ∧
        (∀ i j,‖C i j‖ ≤ g1*Λ) ∧ AEUniformlyElliptic C (g0*α) := by
  let g0 := Real.exp (-J0)
  let g1 := Real.exp J0
  have hg0 : 0 < g0 := Real.exp_pos _
  have hg1 : 0 < g1 := Real.exp_pos _
  refine ⟨g0,g1,hg0,hg1,?_⟩
  intro b hb V hV hb0 α Λ hα hΛ B hBΛ hB
  have hupper (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ V) : |Real.exp (b x)| ≤ g1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb0 x hx))
  have hlower (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ V) : g0 ≤ Real.exp (b x) :=
    Real.exp_le_exp.mpr (abs_le.mp (hb0 x hx)).1
  have hupperAE : ∀ᵐ x ∂domainMeasure n V,|Real.exp (b x)| ≤ g1 :=
    (ae_restrict_mem hV.measurableSet).mono (fun x hx => hupper x hx)
  have hm : AEStronglyMeasurable (fun x => Real.exp (b x)) (domainMeasure n V) :=
    (Real.continuous_exp.comp hb).aestronglyMeasurable
  let C (i j : Fin n) : DerivLp n ∞ V :=
    boundedScalarLpMultiplier (fun x => Real.exp (b x)) hm g1
      hupperAE (B i j)
  have hC (i j : Fin n) :
      (C i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => Real.exp (b x)*B i j x := by
    simpa only [smul_eq_mul] using boundedScalarLpMultiplier_ae
      (fun x => Real.exp (b x)) hm g1 hupperAE (B i j)
  have hCNorm i j : ‖C i j‖ ≤ g1*Λ :=
    (boundedScalarLpMultiplier_norm_le (fun x => Real.exp (b x)) hm g1 hg1.le
      hupperAE (B i j)).trans
      (mul_le_mul_of_nonneg_left (hBΛ i j) hg1.le)
  refine ⟨C,hC,hCNorm,?_⟩
  refine ⟨mul_pos hg0 hα,?_⟩
  filter_upwards [ae_restrict_mem hV.measurableSet,hB.2,ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hC i j))]
    with x hxV hx hcx
  intro ξ
  have hs : 0 ≤ ∑ i : Fin n,ξ i*ξ i :=
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  calc
    (g0*α)*(∑ i : Fin n,ξ i*ξ i) ≤ Real.exp (b x)*(α*(∑ i : Fin n,ξ i*ξ i)) := by
      have hh := mul_le_mul_of_nonneg_right (hlower x hxV) (mul_nonneg hα.le hs)
      simpa only [mul_assoc] using hh
    _ ≤ Real.exp (b x)*(∑ i : Fin n,∑ j : Fin n,B i j x*ξ j*ξ i) :=
      mul_le_mul_of_nonneg_left (hx ξ) (Real.exp_pos _).le
    _ = ∑ i : Fin n,∑ j : Fin n,C i j x*ξ j*ξ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcx i j]
      ring

theorem exists_local_log_budget_uniform_weighted_relative_capped_level_coefficients
    {n : ℕ} (p θ B J0 : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ α Λ α0 : ℝ,0 < α ∧ 0 ≤ Λ ∧ 0 < α0 ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),Continuous b →
      ∀ {V : Set (EuclideanSpace ℝ (Fin n))},IsOpen V →
      (∀ x ∈ V,|b x| ≤ J0) →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        AEStronglyMeasurable g (domainMeasure n V) →
      ∃ C : Fin n → Fin n → DerivLp n ∞ V,
        (∀ i j,(C i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          fun x => Real.exp (b x)*cappedRelativeLevelMatrixEntry p μ ε L θ α0 (g x) i j) ∧
        (∀ i j,‖C i j‖ ≤ Λ) ∧ AEUniformlyElliptic C α := by
  obtain ⟨α0,Λ0,hα0,hΛ0,hLevel⟩ :=
    exists_uniform_relative_capped_level_coefficients (n := n) p θ B hp hθ hθ1
  obtain ⟨g0,g1,hg0,hg1,hWeighted⟩ :=
    exists_local_log_budget_uniform_exponential_weighted_matrix (n := n) J0
  refine ⟨g0*α0,g1*Λ0,α0,mul_pos hg0 hα0,mul_nonneg hg1.le hΛ0,hα0,?_⟩
  intro b hb V hV hb0 μ ε L hμ hμB hε hL g hg
  obtain ⟨D,hD,hDNorm,hDEll⟩ := hLevel μ ε L hμ hμB hε hL g hg
  obtain ⟨C,hC,hCNorm,hCEll⟩ := hWeighted b hb hV hb0 α0 Λ0 hα0 hΛ0 D hDNorm hDEll
  refine ⟨C,?_,hCNorm,hCEll⟩
  intro i j
  filter_upwards [hC i j,hD i j] with x hcx hdx
  rw [hcx,hdx]

end WeightedCalderon.CriticalRegularity
