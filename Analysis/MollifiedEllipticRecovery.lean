module

public import MatrixFriedrichs
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors

/-!
# Actual H1 recovery from the mollified elliptic pairings

The energy estimate uses actual L2 fluxes, positive matrix ellipticity,
Friedrichs commutators and contraction of actual mollification. The H1
representative is constructed using the checked weak-derivative recovery
and the actual Sobolev graph constructor. The pairing identity remains
explicit here; DoubleMollifierTest and the distributional equation supply
it in the final elliptic regularity bridge. No uniformity in an external
semiclassical parameter is inferred from this fixed-coefficient estimate.

New author: Codex AI. Analytic foundations:
PDEAtlas Team, Apache-2.0, immutable pin
5667695a5658fd715b2b0066e961f33fe056b258, rechecked in Lean 4.35.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev Topology
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

def forcingCost (F : Fin n → L2Row n) (c : ℝ) : ℝ := ∑ i, ‖F i‖ ^ 2 / c

def gradientBound (μ : Mollifier n) (A : Fin n → Fin n → Coefficient n)
    (c : ℝ) (u f : L2Row n) (F : Fin n → L2Row n) : ℝ :=
  (‖f‖ * ‖u‖ + forcingCost F c + matrixErrorConstant μ A c * ‖u‖ ^ 2) / (c / 4)

theorem matrixErrorConstant_nonneg
    (μ : Mollifier n) (A : Fin n → Fin n → Coefficient n) {c : ℝ} (hc : 0 < c) :
    0 ≤ matrixErrorConstant μ A c :=
  Finset.sum_nonneg (fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity))

theorem gradientBound_nonneg
    (μ : Mollifier n) (A : Fin n → Fin n → Coefficient n) {c : ℝ} (hc : 0 < c)
    (u f : L2Row n) (F : Fin n → L2Row n) : 0 ≤ gradientBound μ A c u f F := by
  apply div_nonneg
  · exact add_nonneg
      (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.sum_nonneg (fun _ _ ↦ div_nonneg (sq_nonneg _) hc.le)))
      (mul_nonneg (matrixErrorConstant_nonneg μ A hc) (sq_nonneg _))
  · positivity

/-- The actual elliptic pairing identity bounds the full mollified
coordinate-gradient energy by one finite, scale-independent expression. -/
theorem sum_derivative_norm_sq_le_of_pairing
    (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (A : Fin n → Fin n → Coefficient n) {c : ℝ} (hc : 0 < c)
    (hell : ∀ᵐ x ∂domainMeasure n univ, ∀ ξ : Fin n → ℝ,
      c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j,
        (A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1) x * ξ j * ξ i)
    (u f : L2Row n) (F : Fin n → L2Row n)
    (hpair : (∑ i, ⟪flux μ hε A u i, mollifierDerivativeRowCLM μ hε i u⟫_ℝ) =
      ⟪mollifierRowCLM μ hε f, mollifierRowCLM μ hε u⟫_ℝ -
        ∑ i, ⟪mollifierRowCLM μ hε (F i), mollifierDerivativeRowCLM μ hε i u⟫_ℝ) :
    (∑ i, ‖mollifierDerivativeRowCLM μ hε i u‖ ^ 2) ≤ gradientBound μ A c u f F := by
  let v : Fin n → L2Row n := fun i ↦ mollifierDerivativeRowCLM μ hε i u
  have hcoerc := matrix_flux_coercivity μ hε A hc hell u
  rw [hpair] at hcoerc
  have hfPair : ⟪mollifierRowCLM μ hε f, mollifierRowCLM μ hε u⟫_ℝ ≤ ‖f‖ * ‖u‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_mollifierRowCLM_apply_le μ hε f)
        (norm_mollifierRowCLM_apply_le μ hε u) (norm_nonneg _) (norm_nonneg _)))
  have hFi (i : Fin n) : -⟪mollifierRowCLM μ hε (F i), v i⟫_ℝ ≤
      c / 4 * ‖v i‖ ^ 2 + ‖F i‖ ^ 2 / c := by
    have hb : -⟪mollifierRowCLM μ hε (F i), v i⟫_ℝ ≤ ‖F i‖ * ‖v i‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mollifierRowCLM_apply_le μ hε (F i)) (norm_nonneg _)))
    have hy : ‖F i‖ * ‖v i‖ ≤ c / 4 * ‖v i‖ ^ 2 + ‖F i‖ ^ 2 / c := by
      apply (mul_le_mul_iff_right₀ (show 0 < 4 * c by positivity)).mp
      field_simp
      nlinarith [sq_nonneg (c * ‖v i‖ - 2 * ‖F i‖)]
    exact hb.trans hy
  have hFsum : -(∑ i, ⟪mollifierRowCLM μ hε (F i), v i⟫_ℝ) ≤
      c / 4 * ∑ i, ‖v i‖ ^ 2 + forcingCost F c := by
    calc
      _ = ∑ i, -⟪mollifierRowCLM μ hε (F i), v i⟫_ℝ := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i, (c / 4 * ‖v i‖ ^ 2 + ‖F i‖ ^ 2 / c) :=
        Finset.sum_le_sum (fun i _ ↦ hFi i)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum, forcingCost]
  have henergy : c / 4 * ∑ i, ‖v i‖ ^ 2 ≤
      ‖f‖ * ‖u‖ + forcingCost F c + matrixErrorConstant μ A c * ‖u‖ ^ 2 := by
    change c / 2 * ∑ i, ‖v i‖ ^ 2 ≤ _ at hcoerc
    linarith
  change (∑ i, ‖v i‖ ^ 2) ≤
    (‖f‖ * ‖u‖ + forcingCost F c + matrixErrorConstant μ A c * ‖u‖ ^ 2) / (c / 4)
  exact (le_div_iff₀ (by positivity : 0 < c / 4)).mpr (by nlinarith [henergy])

/-- Uniform actual mollified-gradient bounds construct an actual global
H1 graph with the prescribed original L2 value. -/
theorem exists_H1_of_bounded_mollified_derivatives
    (μ : Mollifier n) (u : L2Row n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (ε : ℝ) (hε : 0 < ε),
      (∑ i, ‖mollifierDerivativeRowCLM μ hε i u‖ ^ 2) ≤ C) :
    ∃ U : H¹(ℝ^n), wkpCoordinateCLM (baseIndex n 1) U = u := by
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hR : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  let b : DerivLp n ∞ univ := (memLp_top_const (μ := domainMeasure n univ) (1 : ℝ)).toLp (fun _ ↦ 1)
  have hb : (b : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] fun _ ↦ 1 :=
    (memLp_top_const (μ := domainMeasure n univ) (1 : ℝ)).coeFn_toLp
  have hbV : ∀ᵐ x ∂domainMeasure n univ, x ∈ univ → b x = 1 :=
    hb.mono (fun _ hx _ ↦ hx)
  have hbId (v : L2Row n) : b • v = v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) b v, hb] with x hx hbx
    simpa only [Pi.smul_apply', smul_eq_mul, hbx, one_mul] using hx
  have hdBound (i : Fin n) (k : ℕ) :
      ‖b • mollifierDerivativeRowCLM μ (hε k) i u‖ ≤ Real.sqrt C := by
    rw [hbId]
    have hi : ‖mollifierDerivativeRowCLM μ (hε k) i u‖ ^ 2 ≤ C :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖mollifierDerivativeRowCLM μ (hε k) j u‖)
        (Finset.mem_univ i)).trans (hbound (ε k) (hε k))
    nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C, norm_nonneg (mollifierDerivativeRowCLM μ (hε k) i u)]
  choose g hgnorm hgweak using fun i : Fin n ↦
    exists_L2_weakDerivativeOn_of_bounded_mollifierDerivativeRowCLM μ ε hε hε0 i u b univ hbV
      (Real.sqrt C) (hdBound i)
  let rows := firstOrderRows (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (fun i ↦ (g i : EuclideanSpace ℝ (Fin n) → ℝ))
  have hrows (a : DerivIndex n 1) : MemLp (rows a) 2 (domainMeasure n univ) := by
    rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
    · simpa only [rows, firstOrderRows_baseIndex] using Lp.memLp u
    · simpa only [rows, firstOrderRows_singleDerivIndex] using Lp.memLp (g i)
  have hweak (a : DerivIndex n 1) :
      HasWeakDerivativeOn univ a.toList (u : EuclideanSpace ℝ (Fin n) → ℝ) (rows a) := by
    rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
    · simpa only [rows, firstOrderRows_baseIndex, baseIndex_toList] using
        hasWeakDerivativeOn_nil (memLp_locallyIntegrableOn_domain (Lp.memLp u) (by norm_num))
    · simpa only [rows, firstOrderRows_singleDerivIndex, singleDerivIndex_toList] using hgweak i
  let U := mkWkpSpaceOnOfWeakDerivatives (u : EuclideanSpace ℝ (Fin n) → ℝ) rows
    (firstOrderRows_baseIndex _ _) hrows hweak
  refine ⟨U, Lp.ext ?_⟩
  simpa only [wkpCoordinateCLM_apply, rows, firstOrderRows_baseIndex] using
    mkWkpSpaceOnOfWeakDerivatives_apply_ae (u : EuclideanSpace ℝ (Fin n) → ℝ) rows
      (firstOrderRows_baseIndex _ _) hrows hweak (baseIndex n 1)

/-- The actual elliptic pairings, once derived from the distributional
PDE, therefore yield the actual H1 representative. -/
theorem exists_H1_of_mollified_pairings
    (μ : Mollifier n) (A : Fin n → Fin n → Coefficient n) {c : ℝ} (hc : 0 < c)
    (hell : ∀ᵐ x ∂domainMeasure n univ, ∀ ξ : Fin n → ℝ,
      c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j,
        (A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1) x * ξ j * ξ i)
    (u f : L2Row n) (F : Fin n → L2Row n)
    (hpair : ∀ (ε : ℝ) (hε : 0 < ε),
      (∑ i, ⟪flux μ hε A u i, mollifierDerivativeRowCLM μ hε i u⟫_ℝ) =
        ⟪mollifierRowCLM μ hε f, mollifierRowCLM μ hε u⟫_ℝ -
          ∑ i, ⟪mollifierRowCLM μ hε (F i), mollifierDerivativeRowCLM μ hε i u⟫_ℝ) :
    ∃ U : H¹(ℝ^n), wkpCoordinateCLM (baseIndex n 1) U = u :=
  exists_H1_of_bounded_mollified_derivatives μ u (gradientBound_nonneg μ A hc u f F)
    (fun ε hε ↦ sum_derivative_norm_sq_le_of_pairing μ hε A hc hell u f F (hpair ε hε))

end WeightedCalderon.Friedrichs
