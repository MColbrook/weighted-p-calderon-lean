module
public import UniformSingularPhysical
public import MatrixPhysicalBoundaryForm
public import LinearizedWeakForm
public import BoundaryCollarCutoff

/- Exact full rough-boundary reduction, not a smoothing comparison.
The existing genuine uniform weighted-range/H01 identities are reused.
The new step identifies the literal matrix energy and actual harmonic
Dirichlet state with the same original Frechet tensor on ALL of D.
Codex AI; native matrix forms, uniform tensor
bounds, full trace and closed-range proofs retain their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.LinearizedLocal
open WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem nativeH1MatrixEnergy_eq_linearized_tensor {n : ℕ}
    {Omega : Set (Space n)} (p : ℝ)
    (gamma : Space n → ℝ) (a : Space n → Space n)
    (B : Fin n → Fin n → DerivLp n ∞ Omega)
    (hMatch : ∀ i j,(B i j : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Omega] coefficient p gamma a i j)
    (U V : H¹(Omega)) :
    Integrable (fun x => ⟪wkpGradientCLM U x,
      fluxDerivative p (gamma x) (a x) (wkpGradientCLM V x)⟫_ℝ)
      (SobolevSpace.domainMeasure n Omega) ∧
    nativeH1MatrixEnergy B U V =
      ∫ x,⟪wkpGradientCLM U x,
        fluxDerivative p (gamma x) (a x) (wkpGradientCLM V x)⟫_ℝ
        ∂SobolevSpace.domainMeasure n Omega := by
  classical
  have hRows : ∀ᵐ x ∂SobolevSpace.domainMeasure n Omega,∀ i j : Fin n,
      B i j x=coefficient p gamma a i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hMatch i j
  have hPair := native_matrix_bilinear_integral B
    (fun j => wkpCoordinateCLM (singleDerivIndex n j) U)
    (fun i => wkpCoordinateCLM (singleDerivIndex n i) V)
  have heq : (fun x => ∑ i,∑ j,B i j x *
      wkpCoordinateCLM (singleDerivIndex n j) U x *
      wkpCoordinateCLM (singleDerivIndex n i) V x)
      =ᵐ[SobolevSpace.domainMeasure n Omega]
      fun x => ⟪wkpGradientCLM U x,
        fluxDerivative p (gamma x) (a x) (wkpGradientCLM V x)⟫_ℝ := by
    filter_upwards [hRows,wkpGradientCLM_apply_ae U,wkpGradientCLM_apply_ae V]
      with x hx hu hv
    calc
      _ = ∑ i,∑ j,coefficient p gamma a i j x *
          (wkpGradientCLM U x) j * (wkpGradientCLM V x) i := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hx i j,hu j,hv i]
        rfl
      _ = ⟪fluxDerivative p (gamma x) (a x) (wkpGradientCLM U x),
          wkpGradientCLM V x⟫_ℝ := matrix_bilinear _ _ _
      _ = _ := (real_inner_comm _ _).trans
        (fluxDerivative_symmetric p (gamma x) (a x)
          (wkpGradientCLM V x) (wkpGradientCLM U x))
  exact ⟨hPair.1.congr heq,hPair.2.trans (integral_congr_ae heq)⟩

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
  (c C delta N : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
  (hdelta : 0 < delta) (hN : 0 < N)
  (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
  (hgamma : AEStronglyMeasurable gamma (domainMeasure D.carrier))
  (ha : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hLo : ∀ᵐ x ∂domainMeasure D.carrier,c ≤ gamma x)
  (hHi : ∀ᵐ x ∂domainMeasure D.carrier,gamma x ≤ C)
  (haLo : ∀ᵐ x ∂domainMeasure D.carrier,delta ≤ ‖a x‖)
  (haHi : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖ ≤ N)
  (B : Fin (m+1) → Fin (m+1) →
    DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
  {alpha : ℝ} (hB : AEUniformlyElliptic B alpha)
  (hMatch : ∀ i j,(B i j : Space (m+1) → ℝ)
    =ᵐ[domainMeasure D.carrier] coefficient p gamma a i j)

include D hp c C delta N hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi B hB hMatch

theorem uniformLinearDN_eq_matrixPhysicalBoundaryForm :
    uniformLinearDN D hp c C delta N hc hC hdelta hN gamma a hgamma ha
      hLo hHi haLo haHi = matrixPhysicalBoundaryForm D B hB := by
  apply ContinuousLinearMap.ext
  intro F
  apply ContinuousLinearMap.ext
  intro H
  let U := matrixPhysicalDirichletMap D B hB F
  let V := matrixPhysicalDirichletMap D B hB H
  have hOrth (W : H¹₀((D.carrier : Set (Space (m+1))))) :
      (∫ x,⟪wkpGradientCLM U x,
        fluxDerivative p (gamma x) (a x) (wkpGradientCLM W.val x)⟫_ℝ
          ∂domainMeasure D.carrier)=0 := by
    have he := nativeH1MatrixEnergy_eq_linearized_tensor p gamma a B hMatch U W.val
    exact he.2.symm.trans ((nativeH1MatrixEnergy_H10_right B U W).trans
      (matrixPhysicalDirichletMap_weak D B hB F W))
  calc
    _ = ∫ x,⟪wkpGradientCLM U x,
        fluxDerivative p (gamma x) (a x) (wkpGradientCLM V x)⟫_ℝ
          ∂domainMeasure D.carrier :=
      uniformLinearDN_solution_formula D hp c C delta N hc hC hdelta hN gamma a
        hgamma ha hLo hHi haLo haHi F H U V
        (matrixPhysicalDirichletMap_trace D B hB F) hOrth
        (matrixPhysicalDirichletMap_trace D B hB H)
    _ = nativeH1MatrixEnergy B U V :=
      (nativeH1MatrixEnergy_eq_linearized_tensor p gamma a B hMatch U V).2.symm
    _ = _ := (matrixPhysicalBoundaryForm_apply D B hB F H).symm

theorem superquadraticPhysicalBoundaryForm_eq_matrixPhysicalBoundaryForm
    (hp2 : 2 < p)
    (haLp : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier)) :
    superquadraticPhysicalBoundaryForm D hp2 C N hC hN.le gamma a hgamma
      (hLo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hHi haLp haHi =
        matrixPhysicalBoundaryForm D B hB :=
  (uniformLinearDN_eq_superquadraticPhysicalBoundaryForm D hp c C delta N
    hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi hp2 haLp).symm.trans
      (uniformLinearDN_eq_matrixPhysicalBoundaryForm D hp c C delta N
        hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi B hB hMatch)

theorem regularPhysicalBoundaryForm_eq_matrixPhysicalBoundaryForm
    (hp2 : p < 2) (chi : Space (m+1) → ℝ)
    (hchi : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) chi)
    (hchic : HasCompactSupport chi)
    (hOne : EqOn chi (fun _ => 1) (frontier (D.carrier : Set (Space (m+1))))) :
    regularPhysicalBoundaryForm D hp hp2 C delta hC hdelta gamma a hgamma ha
      (hLo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hHi chi hchi hchic =
        matrixPhysicalBoundaryForm D B hB :=
  (regularPhysicalBoundaryForm_eq_uniformLinearDN D hp hp2 c C delta N
    hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi chi hchi hchic
      (physicalBoundaryCutoff_eq_id_of_one_on_frontier D chi hchi hchic hOne)).trans
    (uniformLinearDN_eq_matrixPhysicalBoundaryForm D hp c C delta N
      hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi B hB hMatch)

end WeightedCalderon.GreenSource
end
