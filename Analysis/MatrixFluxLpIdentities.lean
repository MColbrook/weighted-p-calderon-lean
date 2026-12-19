module

public import MatrixFluxTest

/-! Actual L2 identities for compact matrix-flux tests and the negative
matrix operator source. Finite sums, real coefficient multiplication and
coordinate derivatives are identified by their actual AE representatives;
no integral-interchange or source identity is an assumption.
AI-author Codex AI; native PDEAtlas multiplication and
Mathlib Lp representative calculus retain their Apache-2.0 attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
open CalderonN CalderonN.Elliptic

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 def matrixFluxSource (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (φ : 𝓓(Ω,ℝ)) (i : Fin n) :
    DerivLp n 2 (Ω : Set E) :=
  nativeCompactTestSource (Ω : Set E) (globalizeNativeTest (matrixFluxTest a ha φ i))

 def matrixOperatorSource (Ω : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (φ : 𝓓(Ω,ℝ)) :
    DerivLp n 2 (Ω : Set E) :=
  nativeCompactTestSource (Ω : Set E) (globalizeNativeTest (matrixTestOperator a ha Ω φ))

 theorem matrixFluxSource_eq_sum (Ω : Opens E)
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (φ : 𝓓(Ω,ℝ)) (i : Fin n) :
    matrixFluxSource Ω a ha φ i = ∑ j : Fin n,
      multiplicationCoefficientOperator A i j (nativeCoordinateSource Ω j φ) := by
  have hterm (j : Fin n) :
      (multiplicationCoefficientOperator A i j (nativeCoordinateSource Ω j φ) : E → ℝ)
        =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)]
          fun x => a i j x * PDE.partialDeriv j (φ : E → ℝ) x := by
    filter_upwards [multiplicationCoefficientOperator_apply_ae A i j (nativeCoordinateSource Ω j φ),
      hArep i j,nativeCoordinateSource_ae Ω j φ] with x hx ha hd
    rw [hx,ha,hd]
  apply Lp.ext
  filter_upwards [nativeCompactTestSource_ae (Ω : Set E)
      (globalizeNativeTest (matrixFluxTest a ha φ i)),
    Lp.coeFn_finsetSum Finset.univ
      (fun j : Fin n => multiplicationCoefficientOperator A i j (nativeCoordinateSource Ω j φ)),
    ae_all_iff.mpr hterm] with x hl hs ht
  have hlx : matrixFluxSource Ω a ha φ i x = matrixFluxTest a ha φ i x := hl
  rw [hlx,matrixFluxTest_apply,hs]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => (ht j).symm)

 theorem matrixOperatorSource_eq_neg_sum (Ω : Opens E)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (φ : 𝓓(Ω,ℝ)) :
    matrixOperatorSource Ω a ha φ =
      -(∑ i : Fin n, nativeCoordinateSource Ω i (matrixFluxTest a ha φ i)) := by
  apply Lp.ext
  filter_upwards [nativeCompactTestSource_ae (Ω : Set E)
      (globalizeNativeTest (matrixTestOperator a ha Ω φ)),
    Lp.coeFn_neg (∑ i : Fin n, nativeCoordinateSource Ω i (matrixFluxTest a ha φ i)),
    Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin n => nativeCoordinateSource Ω i (matrixFluxTest a ha φ i)),
    ae_all_iff.mpr (fun i : Fin n => nativeCoordinateSource_ae Ω i (matrixFluxTest a ha φ i))]
      with x hl hn hs hd
  have hlx : matrixOperatorSource Ω a ha φ x = -Lop a (φ : E → ℝ) x := hl
  have hrx : (-(∑ i : Fin n, nativeCoordinateSource Ω i (matrixFluxTest a ha φ i)) :
      DerivLp n 2 (Ω : Set E)) x =
        -(∑ i : Fin n, PDE.partialDeriv i (matrixFluxTest a ha φ i : E → ℝ) x) := by
    rw [hn]
    simp only [Pi.neg_apply]
    rw [hs]
    simp only [Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hd i)
  exact hlx.trans ((congrArg Neg.neg (matrixFluxTest_divergence a ha φ x)).symm.trans hrx.symm)


end WeightedCalderon.DistributionRegularity
end
