module
public import ActualLocalLinearTangentialCommutator
/-! The literal native L-infinity/L2 commutator class has its actual
local pointwise reading. Every sum, negative, product and delta source
uses the genuine Lp representative theorem; no pointwise evaluation of
an L2 class is asserted everywhere. Pinned Mathlib Lp Holder multiplication
and representative algebra are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_scalar_commutator_reading
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (g : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (ar : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (gr : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (fr : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,x∈S → a i j x=ar i j x)
    (hg : ∀ j,∀ᵐ x ∂domainMeasure n Ω,x∈S → g j x=gr j x)
    (hf : ∀ᵐ x ∂domainMeasure n Ω,x∈S → f x=fr x)
    (k : Fin n) :
    ∀ i,∀ᵐ x ∂domainMeasure n Ω,x∈S →
      (-(∑ j,a i j • g j)-(if i=k then f else 0) : DerivLp n 2 Ω) x=
        -(∑ j,ar i j x*gr j x)-(if i=k then fr x else 0) := by
  classical
  intro i
  let Q : DerivLp n 2 Ω := ∑ j,a i j • g j
  have hSum : (Q : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] (fun x => ∑ j,(a i j • g j : DerivLp n 2 Ω) x) := by
    exact Lp.coeFn_fun_finsetSum Finset.univ (fun j => a i j • g j)
  have hProducts : ∀ᵐ x ∂domainMeasure n Ω,∀ j,
      (a i j • g j : DerivLp n 2 Ω) x=a i j x*g j x := by
    apply ae_all_iff.mpr
    intro j
    simpa only [smul_eq_mul] using! Lp.coeFn_lpSMul (r := 2) (a i j) (g j)
  have haAll := ae_all_iff.mpr (fun j => ha i j)
  have hgAll := ae_all_iff.mpr hg
  filter_upwards [Lp.coeFn_sub (-Q) (if i=k then f else 0),
    Lp.coeFn_neg Q,hSum,hProducts,haAll,hgAll,hf,
    Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)] with x hSub hNeg hSumx hProd hax hgx hfx hZero hx
  have hSums :
      (∑ j,(a i j • g j : DerivLp n 2 Ω) x)=∑ j,ar i j x*gr j x := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hProd j,hax j hx,hgx j hx]
  change (-Q-(if i=k then f else 0) : DerivLp n 2 Ω) x=_
  change (-Q-(if i=k then f else 0) : DerivLp n 2 Ω) x=
    (-Q : DerivLp n 2 Ω) x-(if i=k then f else 0 : DerivLp n 2 Ω) x at hSub
  change (-Q : DerivLp n 2 Ω) x=-(Q x) at hNeg
  change (0 : DerivLp n 2 Ω) x=0 at hZero
  rw [hSub,hNeg,hSumx,hSums]
  by_cases hik : i=k
  · simp only [if_pos hik,hfx hx]
  · simp only [if_neg hik,hZero]

end WeightedCalderon.CriticalRegularity
