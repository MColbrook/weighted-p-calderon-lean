module
public import NativeNormalShearCoefficients
import Mathlib.Tactic

/-! Actual pointwise representatives of the constructed shear coefficients and
forcing. Finite L-infinity/L2 sums and measure-preserving AE composition are
proved from actual Lp classes. No coefficient representative or smoothness
certificate for a new operator is assumed.
PDEAtlas graph coordinates and Mathlib Lp finite-sum calculus reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem actual_lp_sum_smul_representative
    {n : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    {ι : Type} [Fintype ι] (O : Set (EuclideanSpace ℝ (Fin n)))
    (c : ι → ℝ) (u : ι → DerivLp n p O)
    (f : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ∀ i, (u i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n O] f i) :
    ((∑ i, c i • u i : DerivLp n p O) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n O] fun x => ∑ i, c i * f i x := by
  have hq (i : ι) :
      ((c i • u i : DerivLp n p O) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n O] fun x => c i * f i x := by
    filter_upwards [Lp.coeFn_smul (c i) (u i),h i] with x hs hf
    rw [hs,Pi.smul_apply,hf,smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • u i),
    ae_all_iff.mpr hq] with x hs hx
  exact hs.trans (Finset.sum_congr rfl fun i _ => hx i)

variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeNormalShearPointCoefficients
    (v : EuclideanSpace ℝ (Fin m))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (i j : Fin (m+1)) (x : EuclideanSpace ℝ (Fin (m+1))) : ℝ :=
  ∑ k : Fin (m+1), ∑ l : Fin (m+1),
    (nativeNormalShearMatrix (-v) i k * nativeNormalShearMatrix (-v) j l) *
      A k l (nativeNormalPointShear v x)

theorem nativeNormalShearCoefficients_ae_of_ae_eq
    (v : EuclideanSpace ℝ (Fin m))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ k l, (a k l : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] A k l)
    (i j : Fin (m+1)) :
    (nativeNormalShearCoefficients v a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        nativeNormalShearPointCoefficients v A i j := by
  have hrow (k : Fin (m+1)) := actual_lp_sum_smul_representative
    (HalfSpace.upper (m+1))
    (fun l => nativeNormalShearMatrix (-v) i k * nativeNormalShearMatrix (-v) j l)
    (fun l => nativeNormalShearLp v (a k l))
    (fun l x => A k l (nativeNormalPointShear v x))
    (fun l => nativeNormalShearLp_ae_of_ae_eq v (a k l) (A k l) (hA k l))
  have hsum := actual_lp_sum_smul_representative
    (HalfSpace.upper (m+1)) (fun _ : Fin (m+1) => (1 : ℝ))
    (fun k => ∑ l : Fin (m+1),
      (nativeNormalShearMatrix (-v) i k * nativeNormalShearMatrix (-v) j l) •
        nativeNormalShearLp v (a k l))
    (fun k x => ∑ l : Fin (m+1),
      (nativeNormalShearMatrix (-v) i k * nativeNormalShearMatrix (-v) j l) *
        A k l (nativeNormalPointShear v x)) hrow
  change (nativeNormalShearCoefficients v a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
      (fun x => ∑ k : Fin (m+1), ∑ l : Fin (m+1),
        (nativeNormalShearMatrix (-v) i k * nativeNormalShearMatrix (-v) j l) *
          A k l (nativeNormalPointShear v x))
  simpa only [nativeNormalShearCoefficients,one_smul,one_mul] using hsum

def nativeNormalShearPointForcing
    (v : EuclideanSpace ℝ (Fin m))
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (i : Fin (m+1)) (x : EuclideanSpace ℝ (Fin (m+1))) : ℝ :=
  ∑ k : Fin (m+1), nativeNormalShearMatrix (-v) i k * f k (nativeNormalPointShear v x)

theorem nativeNormalShearForcing_ae_of_ae_eq
    (v : EuclideanSpace ℝ (Fin m))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hF : ∀ k, (F k : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f k)
    (i : Fin (m+1)) :
    (nativeNormalShearForcing v F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        nativeNormalShearPointForcing v f i :=
  actual_lp_sum_smul_representative (HalfSpace.upper (m+1))
    (fun k => nativeNormalShearMatrix (-v) i k)
    (fun k => nativeNormalShearLp v (F k))
    (fun k x => f k (nativeNormalPointShear v x))
    (fun k => nativeNormalShearLp_ae_of_ae_eq v (F k) (f k) (hF k))

end WeightedCalderon.CriticalRegularity
