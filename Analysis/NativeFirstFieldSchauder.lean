module

public import NativeFirstFieldGradientIdentity
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Bootstrap.HolderDerivatives
public import PDE.FDeriv.Calculus
public import PDE.Spaces.Sobolev.Calculus.Differentiation.Representative

/-!
# Actual H2 first-field equations with Holder data produce C2

Actual H2 gives genuine H1 first weak derivatives. Their true value
representatives are the classical first partials of the given C1 scalar
by weak-derivative uniqueness. The genuine inhomogeneous Schauder theorem
then gives C1 for each partial, hence actual Frechet C2 for the scalar.
This generic bridge takes literal coefficient/forcing hypotheses; the
subsequent source specialization constructs them from the actual original
noncritical annulus and smooth flux, rather than assuming this conclusion.
Reuse: PDEAtlas Team Apache-2.0 Schauder and classical weak reconstruction,
immutable commit 5667695a5658fd715b2b0066e961f33fe056b258. New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem contDiffOn_two_of_actual_H2_first_field_equations {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {q : ℝ≥0∞} (hq2 : 2 < q) (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0))
    (W : WkpSpaceOn n 2 2 Ω) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ContDiffOn ℝ 1 v Ω)
    (hbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] v)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin n → Fin n → DerivLp n 2 Ω)
    (f : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (α Λ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) (K M β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (ha : ∀ i j,HolderOnWith K β (a i j) Ω)
    (hA : ∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] a i j)
    (hBound : ∀ x ∈ Ω,∀ i j,‖a i j x‖ ≤ Λ)
    (hEll : ∀ x ∈ Ω,∀ ξ : Fin n → ℝ,
      α*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,a i j x*ξ j*ξ i)
    (hf : ∀ k i,HolderOnWith M β (f k i) Ω)
    (hF : ∀ k i,(F k i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f k i)
    (hEquation : ∀ k,∀ w : Wkp0SpaceOn n 1 2 Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (partialDerivCLM k W) w=
        ∑ i,⟪F k i,derivCoordCLM i w⟫_ℝ) :
    ContDiffOn ℝ 2 v Ω := by
  have hPartial (k : Fin n) : ContDiffOn ℝ 1 (PDE.partialDeriv k v) Ω := by
    have hRep : (wkpBaseCoordinateCLM (partialDerivCLM k W) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] PDE.partialDeriv k v := by
      rw [native_first_field_base_eq_lower_coordinate]
      exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn hΩ
        (lowerOrderCLM (by omega : 1 ≤ 2) W) hv hbase k
    exact contDiffOn_one_of_holder_coefficients_continuousOn hq2 hq hα hΛ hΩ
      A a hβ hβ1 ha hA hBound hEll (partialDerivCLM k W) (F k) (f k)
      (hf k) (hF k) (hEquation k)
      (fun x hx => (contDiffAt_partialDeriv 0 (hv.contDiffAt (hΩ.mem_nhds hx)) k).continuousAt.continuousWithinAt)
      hRep.symm
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hΩ).mpr
  refine ⟨hv.differentiableOn (by norm_num),by simp,?_⟩
  have heq : fderiv ℝ v=fun x => ∑ k,(PDE.partialDeriv k v) x •
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    funext fun x => fderiv_eq_sum_partialDeriv_smul_proj _ x
  rw [heq]
  exact ContDiffOn.sum fun k _ => (hPartial k).smul contDiffOn_const


end WeightedCalderon.CriticalRegularity
