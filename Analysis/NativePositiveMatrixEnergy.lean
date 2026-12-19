module

public import PDE.Elliptic.Variational.DivergenceForm

/-!
# Positive native matrix energy without a global ellipticity lower bound

The matrix acts on the actual finite family of native L2 coordinate classes.
Almost-everywhere positive semidefiniteness gives its integrated positivity;
almost-everywhere matrix symmetry gives its bilinear symmetry. Positivity at
X plus or minus twice Y then gives the cross-term estimate and the energy
consequence of the literal one-test identity B(X,X) + 2 B(X,Y) = P.
No positive lower ellipticity constant is used.

Proof reuse: the representative/integral argument is adapted from
PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258,
PDE/Elliptic/Variational/DivergenceForm.lean,
aeUniformlyElliptic_energy_le and
symmetricCoefficientOperator_multiplication_of_ae.
New positive-semidefinite interface and energy algebra: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Pointwise nonnegativity on every real vector, with the null set chosen before
the vector. It can therefore be used on genuine measurable L2 vector fields. -/
def AEPositiveSemidefiniteCoefficient
    (a : Fin n → Fin n → DerivLp n ∞ Ω) : Prop :=
  ∀ᵐ x ∂domainMeasure n Ω, ∀ ξ : Fin n → ℝ,
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j x * ξ j * ξ i

/-- The actual L2 multiplication-matrix pairing, with no replaced energy. -/
def nativeMatrixBilinear (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (X Y : Fin n → DerivLp n 2 Ω) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    inner ℝ (multiplicationCoefficientOperator a i j (X j)) (Y i)

/-- The native pairing equals the genuine integrable pointwise matrix pairing. -/
theorem native_matrix_bilinear_integral
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (X Y : Fin n → DerivLp n 2 Ω) :
    Integrable (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      a i j x * X j x * Y i x) (domainMeasure n Ω) ∧
    nativeMatrixBilinear a X Y =
      ∫ x, ∑ i : Fin n, ∑ j : Fin n,
        a i j x * X j x * Y i x ∂domainMeasure n Ω := by
  classical
  have hpt (i j : Fin n) :
      (fun x ↦ inner ℝ
        ((multiplicationCoefficientOperator a i j (X j) : DerivLp n 2 Ω) x)
        (Y i x)) =ᵐ[domainMeasure n Ω]
        fun x ↦ a i j x * X j x * Y i x := by
    filter_upwards [multiplicationCoefficientOperator_apply_ae a i j (X j)]
      with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hc (i j : Fin n) :
      Integrable (fun x ↦ a i j x * X j x * Y i x) (domainMeasure n Ω) :=
    (L2.integrable_inner (𝕜 := ℝ) _ (Y i)).congr (hpt i j)
  refine ⟨integrable_finsetSum _ (fun i _ ↦
    integrable_finsetSum _ (fun j _ ↦ hc i j)), ?_⟩
  symm
  rw [integral_finsetSum _ (fun i _ ↦
    integrable_finsetSum _ (fun j _ ↦ hc i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hc i j)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [L2.inner_def]
    exact (integral_congr_ae (hpt i j)).symm

/-- A pointwise positive semidefinite native matrix has nonnegative actual
integrated energy, even when it has no global positive ellipticity lower bound. -/
theorem native_matrix_bilinear_nonneg
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (ha : AEPositiveSemidefiniteCoefficient a)
    (X : Fin n → DerivLp n 2 Ω) :
    0 ≤ nativeMatrixBilinear a X X := by
  rw [(native_matrix_bilinear_integral a X X).2]
  apply integral_nonneg_of_ae
  filter_upwards [ha] with x hx using hx (fun i ↦ X i x)

/-- Almost-everywhere symmetry of the real matrix gives symmetry of the native
L2 pairing; symmetry of representatives at exceptional points is not required. -/
theorem native_matrix_bilinear_symmetric
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (ha : AESymmetricCoefficient a)
    (X Y : Fin n → DerivLp n 2 Ω) :
    nativeMatrixBilinear a X Y = nativeMatrixBilinear a Y X := by
  classical
  have hs := symmetricCoefficientOperator_multiplication_of_ae a ha
  unfold nativeMatrixBilinear
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        inner ℝ (multiplicationCoefficientOperator a j i (Y i)) (X j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        hs i j (X j) (Y i)
    _ = _ := Finset.sum_comm

/-- Exact expansion of the actual native matrix quadratic form. -/
theorem native_matrix_bilinear_quadratic
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (X Y : Fin n → DerivLp n 2 Ω) (r : ℝ) :
    nativeMatrixBilinear a (X - r • Y) (X - r • Y) =
      nativeMatrixBilinear a X X - r * nativeMatrixBilinear a X Y -
        r * nativeMatrixBilinear a Y X + r^2 * nativeMatrixBilinear a Y Y := by
  classical
  simp only [nativeMatrixBilinear, Pi.sub_apply, Pi.smul_apply,
    map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  ring

/-- Weighted Young inequality from positive semidefiniteness of the actual
matrix, with no use of a global inverse ellipticity constant. -/
theorem native_matrix_bilinear_abs_cross_le
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (hs : AESymmetricCoefficient a)
    (hp : AEPositiveSemidefiniteCoefficient a)
    (X Y : Fin n → DerivLp n 2 Ω) :
    2 * |nativeMatrixBilinear a X Y| ≤
      (1 / 2 : ℝ) * nativeMatrixBilinear a X X +
        2 * nativeMatrixBilinear a Y Y := by
  have hm := native_matrix_bilinear_nonneg a hp (X - (2 : ℝ) • Y)
  have hp' := native_matrix_bilinear_nonneg a hp (X - (-2 : ℝ) • Y)
  rw [native_matrix_bilinear_quadratic,
    native_matrix_bilinear_symmetric a hs Y X] at hm hp'
  have hb : |nativeMatrixBilinear a X Y| ≤
      nativeMatrixBilinear a X X / 4 + nativeMatrixBilinear a Y Y := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hm, hp']
  nlinarith only [hb]

/-- Consequence of the literal squared-cutoff test balance. The premise is its
actual bilinear identity, rather than a desired norm or energy estimate. -/
theorem native_matrix_bilinear_energy_le_of_single_equation
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (hs : AESymmetricCoefficient a)
    (hp : AEPositiveSemidefiniteCoefficient a)
    (X Y : Fin n → DerivLp n 2 Ω) (P : ℝ)
    (heq : nativeMatrixBilinear a X X +
      2 * nativeMatrixBilinear a X Y = P) :
    nativeMatrixBilinear a X X ≤
      4 * nativeMatrixBilinear a Y Y + 2 * P := by
  have hc := native_matrix_bilinear_abs_cross_le a hs hp X Y
  have hl := neg_le_abs (nativeMatrixBilinear a X Y)
  nlinarith only [hc, hl, heq]


end WeightedCalderon.CriticalRegularity
