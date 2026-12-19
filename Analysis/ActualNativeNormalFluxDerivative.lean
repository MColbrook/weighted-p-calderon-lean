module
public import ActualLocalH1FluxScalarSource
/-! The original LOCAL weak divergence law of a genuine H1 flux determines its
actual normal weak derivative. The scalar source is identified by the true
compact-test fundamental lemma. Finite Lp sums and negation are read only by
their almost-everywhere identities. The source sign is -div Q=f.
No pointwise divergence or normal derivative identity is a premise.
Attributed PDEAtlas native weak integration by parts, project local source
uniqueness and Mathlib finite-sum/AE calculus reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem actual_native_normal_flux_derivative_of_local_weak_equation {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (f : DerivLp n 2 Ω) (normal : Fin n)
    (hWeak : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ S → baseCoordCLM V x=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪f,baseCoordCLM V⟫_ℝ) :
    (wkpCoordinateCLM (singleDerivIndex n normal) (Q normal) :
      EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (Ω∩S)] fun x =>
        -f x-∑ i : Fin n,if i=normal then 0 else
          wkpCoordinateCLM (singleDerivIndex n i) (Q i) x := by
  classical
  let D (i : Fin n) : DerivLp n 2 Ω :=
    wkpCoordinateCLM (singleDerivIndex n i) (Q i)
  let SumD : DerivLp n 2 Ω := ∑ i,D i
  obtain ⟨F,hF,hFAE,_⟩ := exists_actual_local_native_H1_flux_scalar_source hΩ hS Q
    (fun i => wkpBaseCoordinateCLM (Q i)) f
    (fun i => Eventually.of_forall (fun x hx => rfl)) hWeak
  have hSource : (F : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => -(∑ i,D i x) := by
    rw [hF]
    filter_upwards [Lp.coeFn_neg SumD,Lp.coeFn_fun_finsetSum Finset.univ D]
      with x hNeg hSum
    change (-SumD) x=_
    change (-SumD) x = -SumD x at hNeg
    change SumD x = ∑ i,D i x at hSum
    rw [hNeg,hSum]
  have hμ : domainMeasure n (Ω∩S) ≤ domainMeasure n Ω := domainMeasure_le inter_subset_left
  have hLaw : (f : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (Ω∩S)] fun x => -(∑ i,D i x) :=
    hFAE.symm.trans (hSource.filter_mono (ae_mono hμ))
  filter_upwards [hLaw] with x hx
  have hSplit : (∑ i,D i x)=D normal x+
      ∑ i : Fin n,if i=normal then 0 else D i x := by
    calc
      (∑ i,D i x)=∑ i : Fin n,
          ((if i=normal then D i x else 0)+(if i=normal then 0 else D i x)) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i=normal <;> simp only [h,ite_true,ite_false,zero_add,add_zero]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  change D normal x = -f x-∑ i : Fin n,if i=normal then 0 else D i x
  linarith only [hx,hSplit]

end WeightedCalderon.CriticalRegularity
