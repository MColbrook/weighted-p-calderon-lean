module
public import ActualFirstTransportPhaseZeroObstruction
/-! Literal first-weight CR source with theta=0 implies the manuscript's
phase obstruction. The exact source constants are reused from FirstTransport;
the two component derivative identities are DERIVED here. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_coordinateDerivative_eq_partialDeriv
    {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    coordinateDerivative i f=PDE.partialDeriv i f := by
  funext x
  unfold coordinateDerivative PDE.partialDeriv
  congr 1
  ext j
  simp [EuclideanSpace.basisFun_apply,Pi.single_apply]

theorem actual_phase_zero_CR_source_obstruction
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (p : ℝ) (hp : 1<p) (a c : Fin n)
    (ell b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hell : ContDiffOn ℝ 2 ell U) (hb : ContDiffOn ℝ 2 b U)
    (hCR : ∀ x∈U,
      (coordinateDerivative a ell x : ℂ)+
        Complex.I*(coordinateDerivative c ell x : ℂ)=
      cellCRForcing p hp (firstWeightForcing p hp a c b) x) :
    (∀ x∈U, ((2-p)/(2*p*(p-1)))*
      PDE.partialDeriv a (PDE.partialDeriv c b) x=0) ∧
    (p≠2 → ∀ x∈U,PDE.partialDeriv a (PDE.partialDeriv c b) x=0) := by
  have hFirst : ∀ x∈U,PDE.partialDeriv a ell x=
      (-(p+2)/(4*p*(p-1)))*PDE.partialDeriv a b x := by
    intro x hx
    have h := congrArg Complex.re (hCR x hx)
    rw [firstWeightForcing_CR_source] at h
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,mul_zero,mul_one,sub_zero,zero_sub,add_zero,zero_add] at h
    simpa only [actual_coordinateDerivative_eq_partialDeriv] using! h
  have hSecond : ∀ x∈U,PDE.partialDeriv c ell x=
      (-(3*p-2)/(4*p*(p-1)))*PDE.partialDeriv c b x := by
    intro x hx
    have h := congrArg Complex.im (hCR x hx)
    rw [firstWeightForcing_CR_source] at h
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,mul_zero,mul_one,sub_zero,zero_sub,add_zero,zero_add] at h
    simpa only [actual_coordinateDerivative_eq_partialDeriv] using! h
  exact ⟨actual_first_transport_phase_zero_obstruction
    U hU p hp a c ell b hell hb hFirst hSecond,
    fun hp2 => actual_first_transport_phase_zero_mixed_log_weight_vanishes
      U hU p hp hp2 a c ell b hell hb hFirst hSecond⟩

end WeightedCalderon.Profile
end
