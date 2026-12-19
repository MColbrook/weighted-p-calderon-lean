module

public import PDE.Spaces.Sobolev.Approximation.Mollification.CutoffCoercivity
public import PDE.Spaces.Sobolev.Approximation.Mollification.WeakRecovery
public import Mathlib

/-!
# Actual matrix ellipticity and matrix Friedrichs fluxes on L2 input

Pointwise matrix ellipticity is integrated in the actual L2 space. The
mollified distributional flux is the actual row sum of derivative-kernel
and differentiated-coefficient convolutions. Its error has a proved
scale-independent norm bound on arbitrary actual L2 input.

Reused analytic commutator proofs: PDEAtlas Team, Apache-2.0, immutable pin
5667695a5658fd715b2b0066e961f33fe056b258, rechecked at Lean 4.35.0.
New matrix assembly proofs: Codex AI.
No H1 regularity of the input is assumed; this file is authored work,
not an independent review of its proofs.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

/-- Actual pointwise matrix ellipticity implies coercivity of the actual
matrix multiplier quadratic form on arbitrary scalar L2 rows. -/
theorem matrix_L2_coercivity
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (a : Fin n → Fin n → Lp ℝ ∞ ν) (c : ℝ)
    (hell : ∀ᵐ x ∂ν, ∀ ξ : Fin n → ℝ,
      c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ j * ξ i)
    (v : Fin n → Lp ℝ 2 ν) :
    c * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ⟪∑ j, a i j • v j, v i⟫_ℝ := by
  have hi (i : Fin n) : Integrable (fun x ↦ (v i x) ^ 2) ν := by
    simpa only [Real.inner_apply, pow_two] using (L2.integrable_inner (𝕜 := ℝ) (v i) (v i))
  have hij (i j : Fin n) : Integrable (fun x ↦ (a i j • v j) x * v i x) ν := by
    simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜 := ℝ) (a i j • v j) (v i))
  have hleft : c * ∑ i, ‖v i‖ ^ 2 = ∫ x, c * ∑ i, (v i x) ^ 2 ∂ν := by
    rw [integral_const_mul, integral_finset_sum _ (fun i _ ↦ hi i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  have hright : (∫ x, ∑ i, ∑ j, (a i j • v j) x * v i x ∂ν) =
      ∑ i, ⟪∑ j, a i j • v j, v i⟫_ℝ := by
    rw [integral_finset_sum _ (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦ hij i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ ↦ hij i j), sum_inner]
    simp only [L2.inner_def, Real.inner_apply]
  have hprod : ∀ᵐ x ∂ν, ∀ i j : Fin n, (a i j • v j) x = a i j x * v j x := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (a i j) (v j)] with x hx
    simpa only [smul_eq_mul, Pi.mul_apply] using hx
  have hpoint : ∀ᵐ x ∂ν,
      c * ∑ i, (v i x) ^ 2 ≤ ∑ i, ∑ j, (a i j • v j) x * v i x := by
    filter_upwards [hell, hprod] with x hx hpx
    simpa only [hpx] using hx (fun i ↦ v i x)
  calc
    _ = ∫ x, c * ∑ i, (v i x) ^ 2 ∂ν := hleft
    _ ≤ ∫ x, ∑ i, ∑ j, (a i j • v j) x * v i x ∂ν :=
      integral_mono_ae ((integrable_finset_sum _ (fun i _ ↦ hi i)).const_mul c)
        (integrable_finset_sum _ (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦ hij i j))) hpoint
    _ = _ := hright

abbrev Coefficient (n : ℕ) := WkpSpaceOn n 1 ∞ univ
abbrev L2Row (n : ℕ) := DerivLp n 2 univ

/-- Exact scalar commutator constant, independent of every positive scale. -/
def entryConstant (μ : Mollifier n) (A : Coefficient n) (j : Fin n) : ℝ :=
  (∑ l : Fin n, ‖(A : WkpAmbientOn n 1 ∞ univ) (singleDerivIndex n l)‖) *
      (∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖) +
    ‖(A : WkpAmbientOn n 1 ∞ univ) (singleDerivIndex n j)‖

theorem entryConstant_nonneg (μ : Mollifier n) (A : Coefficient n) (j : Fin n) :
    0 ≤ entryConstant μ A j := by
  exact add_nonneg
    (mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
      (integral_nonneg (fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (norm_nonneg _)

def rowConstant (μ : Mollifier n) (A : Fin n → Fin n → Coefficient n) (i : Fin n) : ℝ :=
  ∑ j, entryConstant μ (A i j) j

theorem rowConstant_nonneg (μ : Mollifier n) (A : Fin n → Fin n → Coefficient n) (i : Fin n) :
    0 ≤ rowConstant μ A i :=
  Finset.sum_nonneg (fun j _ ↦ entryConstant_nonneg μ (A i j) j)

/-- The actual matrix distributional flux, mollified in each differentiated
coordinate using the distributional product rule. -/
def flux (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (A : Fin n → Fin n → Coefficient n) (u : L2Row n) (i : Fin n) : L2Row n :=
  ∑ j, (mollifierDerivativeRowCLM μ hε j
      (((A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1)) • u) -
    mollifierRowCLM μ hε
      (((A i j : WkpAmbientOn n 1 ∞ univ) (singleDerivIndex n j)) • u))

def rowError (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (A : Fin n → Fin n → Coefficient n) (u : L2Row n) (i : Fin n) : L2Row n :=
  ∑ j, mollifierTransportCommutatorCLM μ hε (A i j) j u

/-- A row of the matrix error is bounded on every actual L2 input by an
explicit coefficient/kernel constant, uniformly over positive scales. -/
theorem norm_rowError_le (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (A : Fin n → Fin n → Coefficient n) (u : L2Row n) (i : Fin n) :
    ‖rowError μ hε A u i‖ ≤ rowConstant μ A i * ‖u‖ := by
  calc
    _ ≤ ∑ j, ‖mollifierTransportCommutatorCLM μ hε (A i j) j u‖ := norm_sum_le _ _
    _ ≤ ∑ j, entryConstant μ (A i j) j * ‖u‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact norm_mollifierTransportCommutatorCLM_apply_le μ hε (A i j) j u
    _ = _ := by simp only [rowConstant, Finset.sum_mul]

/-- Exact flux/error decomposition. No weak derivative of u occurs in
its construction or in this actual L2 identity. -/
theorem flux_eq_principal_sub_error (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (A : Fin n → Fin n → Coefficient n) (u : L2Row n) (i : Fin n) :
    flux μ hε A u i =
      (∑ j, ((A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1)) •
        mollifierDerivativeRowCLM μ hε j u) - rowError μ hε A u i := by
  unfold flux rowError
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mollifierTransportCommutatorCLM_apply]
  abel

def matrixErrorConstant (μ : Mollifier n) (A : Fin n → Fin n → Coefficient n) (c : ℝ) : ℝ :=
  ∑ i, (rowConstant μ A i) ^ 2 / (2 * c)

/-- Matrix coercivity of the actual mollified distributional flux on
arbitrary L2 input. The error constant is explicit and independent of the
positive scale. The positive lower bound concerns the full matrix. -/
theorem matrix_flux_coercivity (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (A : Fin n → Fin n → Coefficient n) {c : ℝ} (hc : 0 < c)
    (hell : ∀ᵐ x ∂domainMeasure n univ, ∀ ξ : Fin n → ℝ,
      c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j,
        (A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1) x * ξ j * ξ i)
    (u : L2Row n) :
    c / 2 * ∑ i, ‖mollifierDerivativeRowCLM μ hε i u‖ ^ 2 ≤
      (∑ i, ⟪flux μ hε A u i, mollifierDerivativeRowCLM μ hε i u⟫_ℝ) +
        matrixErrorConstant μ A c * ‖u‖ ^ 2 := by
  let v : Fin n → L2Row n := fun i ↦ mollifierDerivativeRowCLM μ hε i u
  let a : Fin n → Fin n → DerivLp n ∞ univ :=
    fun i j ↦ (A i j : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1)
  have hm := matrix_L2_coercivity a c hell v
  have hf (i : Fin n) : flux μ hε A u i =
      (∑ j, a i j • v j) - rowError μ hε A u i :=
    flux_eq_principal_sub_error μ hε A u i
  have he (i : Fin n) : ⟪rowError μ hε A u i, v i⟫_ℝ ≤
      c / 2 * ‖v i‖ ^ 2 + (rowConstant μ A i) ^ 2 / (2 * c) * ‖u‖ ^ 2 := by
    have herror : |⟪rowError μ hε A u i, v i⟫_ℝ| ≤
        rowConstant μ A i * ‖u‖ * ‖v i‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_rowError_le μ hε A u i) (norm_nonneg _))
    have hyoung : rowConstant μ A i * ‖u‖ * ‖v i‖ ≤
        c / 2 * ‖v i‖ ^ 2 + (rowConstant μ A i) ^ 2 / (2 * c) * ‖u‖ ^ 2 := by
      apply (mul_le_mul_iff_right₀ (show 0 < 2 * c by positivity)).mp
      field_simp
      nlinarith [sq_nonneg (c * ‖v i‖ - rowConstant μ A i * ‖u‖)]
    exact (le_abs_self _).trans (herror.trans hyoung)
  have hmain : (∑ i, ⟪∑ j, a i j • v j, v i⟫_ℝ) =
      (∑ i, ⟪flux μ hε A u i, v i⟫_ℝ) +
        ∑ i, ⟪rowError μ hε A u i, v i⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf i, inner_sub_left]
    ring
  have herrorSum : (∑ i, ⟪rowError μ hε A u i, v i⟫_ℝ) ≤
      c / 2 * ∑ i, ‖v i‖ ^ 2 + matrixErrorConstant μ A c * ‖u‖ ^ 2 := by
    calc
      _ ≤ ∑ i, (c / 2 * ‖v i‖ ^ 2 + (rowConstant μ A i) ^ 2 / (2 * c) * ‖u‖ ^ 2) :=
        Finset.sum_le_sum (fun i _ ↦ he i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, matrixErrorConstant, Finset.sum_mul]
  rw [hmain] at hm
  change c / 2 * ∑ i, ‖v i‖ ^ 2 ≤
    (∑ i, ⟪flux μ hε A u i, v i⟫_ℝ) + matrixErrorConstant μ A c * ‖u‖ ^ 2
  linarith

end WeightedCalderon.Friedrichs
