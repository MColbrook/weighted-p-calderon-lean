module

public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Bootstrap.WeakFlux

/-!
# Genuine distributional differentiation of a native H1 flux

Every flux coordinate is an actual first-order native weak graph. The true
weak derivative, compact derivative tests and actual smooth mixed-test
commutation prove that its derivative flux is divergence free. The actual
L2 realization and H10 test density then give the full native pairing.
No C1 flux, differentiated equation, state regularity or derivative
certificate is supplied. This is the weak seed needed before the actual
noncritical original gradient acquires a second classical derivative.
Reuse: PDEAtlas Team Apache-2.0 weak derivative/test and density proofs,
immutable commit 5667695a5658fd715b2b0066e961f33fe056b258. The C1 analogue
in Bootstrap.WeakFlux supplies the test-commutation pattern; here actual
native H1 weak rows replace every classical flux differentiability premise.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_flux_test_integral_eq_restriction {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (φ : TestFunctionOn n Ω) (i : Fin n) :
    (∫ x,Q x*(∂[i] φ.1.toFun) x ∂domainMeasure n Ω)=
      ∫ x,Q x*(∂[i] φ.1.toFun) x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hs := (tsupport_fderiv_apply_subset ℝ (f := φ.1.toFun)
    (EuclideanSpace.single i (1 : ℝ))).trans φ.2
  have hz : (∂[i] φ.1.toFun) x=0 := by
    by_contra hne
    exact hx (hs (subset_tsupport _ hne))
  rw [hz,mul_zero]

theorem native_H1_zero_weak_divergence_differentiated {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω)
    (hQ : HasZeroWeakDivergenceOn Ω (fun i => wkpBaseCoordinateCLM (Q i)))
    (k : Fin n) :
    HasZeroWeakDivergenceOn Ω
      (fun i => wkpCoordinateCLM (singleDerivIndex n k) (Q i)) := by
  intro φ
  let ψ := φ.iteratedPartialDeriv [k]
  have ht := hQ ψ
  have hp (i : Fin n) :
      (∫ x,wkpBaseCoordinateCLM (Q i) x*(∂[i] ψ.1.toFun) x)=
        -(∫ x,wkpCoordinateCLM (singleDerivIndex n k) (Q i) x*(∂[i] φ.1.toFun) x) := by
    rw [← native_flux_test_integral_eq_restriction,← native_flux_test_integral_eq_restriction]
    have hw : HasWeakDerivativeOn Ω [k]
        (wkpBaseCoordinateCLM (Q i))
        (wkpCoordinateCLM (singleDerivIndex n k) (Q i)) := by
      simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
        (Q i).property (singleDerivIndex n k)
    have hc : ∂[i] ψ.1.toFun=∂[k] (φ.iteratedPartialDeriv [i]).1.toFun := by
      have h := iteratedPartialDeriv_congr_perm_smooth φ.1.contDiff (List.Perm.swap i k [])
      change ∂[i] (φ.iteratedPartialDeriv [k]).1.toFun=_
      rw [TestFunctionOn.iteratedPartialDeriv_toFun,TestFunctionOn.iteratedPartialDeriv_toFun]
      simpa only [iteratedPartialDeriv,TestFunction.toFun_eq_coe] using h.symm
    rw [hc]
    simpa only [TestFunctionOn.iteratedPartialDeriv_toFun,iteratedPartialDeriv,
      List.length_cons,List.length_nil,Nat.zero_add,pow_one,neg_one_mul] using
        hw (φ.iteratedPartialDeriv [i]).1 (φ.iteratedPartialDeriv [i]).2
  simp_rw [hp] at ht
  simpa only [Finset.sum_neg_distrib,neg_eq_zero] using ht

theorem native_H1_zero_weak_pairing_differentiated {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω)
    (hQ : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=0)
    (k : Fin n) (v : Wkp0SpaceOn n 1 2 Ω) :
    (∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),derivCoordCLM i v⟫_ℝ)=0 := by
  have hdiv := hasZeroWeakDivergenceOn_of_pairing
    (fun i => wkpBaseCoordinateCLM (Q i)) (fun _ => Filter.EventuallyEq.rfl) hQ
  exact (native_H1_zero_weak_divergence_differentiated Q hdiv k).pairing
    (fun i => wkpCoordinateCLM (singleDerivIndex n k) (Q i))
      (fun _ => Filter.EventuallyEq.rfl) v


end WeightedCalderon.CriticalRegularity
