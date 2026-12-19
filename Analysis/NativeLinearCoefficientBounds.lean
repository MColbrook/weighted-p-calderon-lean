module

public import EllipticCutoffFamilies
public import PDE.Elliptic.Variational.InteriorLowerOrder

/-!
# Actual native divergence coefficients and their semiclassical norm budgets

For P=h² A_ij partial_i partial_j+h b_j partial_j+c, the native
operator -P has drift h² div(A)-h b and potential -c. These are actual
L-infinity classes assembled from genuine graph derivative rows.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff

variable {n : ℕ}

def nativeFullLinearDrift (h : ℝ)
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n)) (j : Fin n) : DerivLp n ∞ Set.univ :=
  h ^ 2 • (∑ i : Fin n, wkpCoordinateCLM (singleDerivIndex n i) (A (.inr (.inr (i,j))))) -
    h • wkpBaseCoordinateCLM (A (.inr (.inl j)))

def nativeFullLinearPotential
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n)) : DerivLp n ∞ Set.univ :=
  -wkpBaseCoordinateCLM (A (.inl ()))

theorem nativeFullLinearDrift_norm_le (h : ℝ) (hh : 0 < h)
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n)) (B : ℝ)
    (hBase : ∀ t, ‖wkpBaseCoordinateCLM (A t)‖ ≤ B)
    (hNorm : ∀ t, ‖A t‖ ≤ B / h) (j : Fin n) :
    ‖nativeFullLinearDrift h A j‖ ≤ h * (((n : ℝ) + 1) * B) := by
  have hd (i : Fin n) :
      ‖wkpCoordinateCLM (singleDerivIndex n i) (A (.inr (.inr (i,j))))‖ ≤ B / h := by
    change ‖(A (.inr (.inr (i,j)))).val (singleDerivIndex n i)‖ ≤ _
    exact (PiLp.norm_apply_le _ _).trans (hNorm _)
  have hs : ‖∑ i : Fin n, wkpCoordinateCLM (singleDerivIndex n i) (A (.inr (.inr (i,j))))‖ ≤
      (n : ℝ) * (B / h) := by
    calc
      _ ≤ ∑ i : Fin n, ‖wkpCoordinateCLM (singleDerivIndex n i) (A (.inr (.inr (i,j))))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, B / h := Finset.sum_le_sum (fun i _ => hd i)
      _ = _ := by simp
  unfold nativeFullLinearDrift
  calc
    _ ≤ ‖h ^ 2 • (∑ i : Fin n, wkpCoordinateCLM (singleDerivIndex n i) (A (.inr (.inr (i,j)))))‖ +
        ‖h • wkpBaseCoordinateCLM (A (.inr (.inl j)))‖ := norm_sub_le _ _
    _ = h ^ 2 * ‖∑ i : Fin n, wkpCoordinateCLM (singleDerivIndex n i) (A (.inr (.inr (i,j))))‖ +
        h * ‖wkpBaseCoordinateCLM (A (.inr (.inl j)))‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg h), abs_of_pos hh]
    _ ≤ h ^ 2 * ((n : ℝ) * (B / h)) + h * B :=
      add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg h))
        (mul_le_mul_of_nonneg_left (hBase _) hh.le)
    _ = _ := by field_simp

theorem nativeFullLinearPotential_norm_le
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n)) (B : ℝ)
    (hBase : ∀ t, ‖wkpBaseCoordinateCLM (A t)‖ ≤ B) :
    ‖nativeFullLinearPotential A‖ ≤ B := by
  rw [nativeFullLinearPotential, norm_neg]
  exact hBase _

set_option maxHeartbeats 1000000 in
theorem nativeFullLinearDrift_ae (h : ℝ)
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n))
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hrows : ∀ t, ∀ α : DerivIndex n 1,
      ((A t : WkpAmbientOn n 1 ∞ Set.univ) α : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
        PDE.iteratedPartialDeriv α.toList (F t)) (j : Fin n) :
    (nativeFullLinearDrift h A j : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      (fun x => h ^ 2 * (∑ i : Fin n, PDE.partialDeriv i (F (.inr (.inr (i,j)))) x) -
        h * F (.inr (.inl j)) x) := by
  classical
  let D : Fin n → DerivLp n ∞ Set.univ := fun i =>
    wkpCoordinateCLM (singleDerivIndex n i) (A (.inr (.inr (i,j))))
  let C := wkpBaseCoordinateCLM (A (.inr (.inl j)))
  have hd (i : Fin n) : (D i : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      PDE.partialDeriv i (F (.inr (.inr (i,j)))) := by
    simpa only [D, wkpCoordinateCLM_apply, singleDerivIndex_toList, PDE.iteratedPartialDeriv] using
      hrows (.inr (.inr (i,j))) (singleDerivIndex n i)
  have hc : (C : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ] F (.inr (.inl j)) := by
    simpa only [C, wkpBaseCoordinateCLM_apply, baseIndex_toList, PDE.iteratedPartialDeriv] using
      hrows (.inr (.inl j)) (baseIndex n 1)
  filter_upwards [Lp.coeFn_sub (h ^ 2 • ∑ i, D i) (h • C),
    Lp.coeFn_smul (h ^ 2) (∑ i, D i), Lp.coeFn_smul h C,
    Lp.coeFn_finsetSum Finset.univ D, ae_all_iff.mpr hd, hc] with x hsub hs1 hs2 hsum hd hc
  change (h ^ 2 • (∑ i, D i) - h • C : DerivLp n ∞ Set.univ) x = _
  rw [hsub, Pi.sub_apply, hs1, hs2]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsum, hc]
  simp only [Finset.sum_apply]
  simp_rw [hd]

theorem nativeFullLinearPotential_ae
    (A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n))
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hbase : (wkpBaseCoordinateCLM (A (.inl ())) : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      F (.inl ())) :
    (nativeFullLinearPotential A : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      (fun x => -F (.inl ()) x) := by
  filter_upwards [Lp.coeFn_neg (wkpBaseCoordinateCLM (A (.inl ()))), hbase] with x hn hx
  change (-wkpBaseCoordinateCLM (A (.inl ())) : DerivLp n ∞ Set.univ) x = _
  rw [hn]
  change -wkpBaseCoordinateCLM (A (.inl ())) x = _
  rw [hx]


end WeightedCalderon.Profile
