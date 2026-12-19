module

public import LinearizedClassicalEquation
public import PDE.Elliptic.Regularity.Interior.Schauder.Reconstruction.FluxEquation

/-! The genuine inhomogeneous classical equation for a smooth representative
of a tested DJ source solution. This adapts the already attributed PDEAtlas
FluxEquation proof to compact tests alone, rather than requiring an L2 flux
on the whole regular region. Thus no global upper tensor or lower gradient
band is introduced. Actual classical-to-weak integration by parts and weak
derivative uniqueness prove the source equation pointwise.
Reuse: PDEAtlas Team, Apache-2.0, immutable pin recorded in the dossier;
new compact-test / DJ representative assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.LinearizedLocal
open MeasureTheory Filter Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Distributions

variable {n : ℕ}

 theorem classical_negative_divergence_eq_source_of_inner_tests
    (U : Set (Space n)) (hU : IsOpen U) (Q : Space n → Space n)
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q U)
    (g : Space n → ℝ) (hg : ContinuousOn g U)
    (htest : ∀ φ : TestFunctionOn n U,
      (∫ x, ⟪Q x,gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n U) =
        ∫ x, g x * φ.1.toFun x ∂SobolevSpace.domainMeasure n U) :
    ∀ x ∈ U, -(∑ i : Fin n, PDE.partialDeriv i (fun y => Q y i) x) = g x := by
  have hQc (i : Fin n) (x : Space n) (hx : x ∈ U) :
      ContDiffAt ℝ 1 (fun y => Q y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hQ |>.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hd (i : Fin n) : HasWeakDerivativeOn U [i] (fun x => Q x i)
      (PDE.partialDeriv i (fun x => Q x i)) :=
    hasWeakDerivativeOn_of_contDiffAt_one hU (hQc i) i
  have hc : ContinuousOn (fun x => -(∑ i : Fin n, PDE.partialDeriv i (fun y => Q y i) x)) U := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i hi x hx
    exact (PDE.contDiffAt_partialDeriv 0 (hQc i x hx) i).continuousAt.continuousWithinAt
  have hnil : HasWeakDerivativeOn U [] g (fun x => -(∑ i : Fin n, PDE.partialDeriv i (fun y => Q y i) x)) := by
    refine ⟨hg.locallyIntegrableOn hU.measurableSet,hc.locallyIntegrableOn hU.measurableSet,?_⟩
    intro φ hφ
    let test : TestFunctionOn n U := ⟨φ,hφ⟩
    have hfirst (i : Fin n) : Integrable
        (fun x => Q x i * PDE.partialDeriv i φ.toFun x) (SobolevSpace.domainMeasure n U) := by
      have hFi : ContinuousOn (fun x => Q x i) U :=
        fun x hx => (hQc i x hx).continuousAt.continuousWithinAt
      have hCs : HasCompactSupport (PDE.partialDeriv i φ.toFun) :=
        (show HasCompactSupport φ.toFun from φ.hasCompactSupport).fderiv_apply ℝ (EuclideanSpace.single i 1)
      have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (PDE.partialDeriv i φ.toFun) :=
        ((show ContDiff ℝ (⊤ : ℕ∞) φ.toFun from φ.contDiff).fderiv_right (by simp)).clm_apply contDiff_const
      exact (Nonlinear.integrable_compact_test_mul_of_continuousOn U _ _ hFi hSmooth.continuous hCs
        ((PDE.tsupport_iteratedPartialDeriv_subset [i] φ.toFun).trans hφ)).restrict
    have heq : (∫ x, ⟪Q x,gradient φ.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n U) =
        ∑ i : Fin n, ∫ x, Q x i * PDE.partialDeriv i φ.toFun x ∂SobolevSpace.domainMeasure n U := by
      have hpoint (x : Space n) : ⟪Q x,gradient φ.toFun x⟫_ℝ =
          ∑ i : Fin n, Q x i * PDE.partialDeriv i φ.toFun x := by
        rw [EuclideanSpace.real_inner_eq_sum]
        simp only [PDE.gradient_apply_eq_partialDeriv]
      simp_rw [hpoint]
      exact integral_finsetSum _ (fun i _ => hfirst i)
    have hterm (i : Fin n) :
        (∫ x, Q x i * PDE.partialDeriv i φ.toFun x ∂SobolevSpace.domainMeasure n U) =
          -(∫ x, PDE.partialDeriv i (fun y => Q y i) x * φ.toFun x ∂SobolevSpace.domainMeasure n U) := by
      simpa only [PDE.iteratedPartialDeriv,List.length_cons,List.length_nil,Nat.zero_add,pow_one,neg_one_mul]
        using hd i φ hφ
    have he := htest test
    rw [heq] at he
    simp only [hterm] at he
    have hi : (∫ x, -(∑ i : Fin n, PDE.partialDeriv i (fun y => Q y i) x) * φ.toFun x
        ∂SobolevSpace.domainMeasure n U) =
        ∑ i : Fin n, -(∫ x, PDE.partialDeriv i (fun y => Q y i) x * φ.toFun x ∂SobolevSpace.domainMeasure n U) := by
      simp only [neg_mul,Finset.sum_mul,integral_neg,Finset.sum_neg_distrib]
      congr 1
      exact integral_finsetSum _ (fun i _ => (hd i).integrable_mul_testFunction φ hφ)
    simpa only [PDE.iteratedPartialDeriv,List.length_nil,pow_zero,one_mul] using he.symm.trans hi.symm
  have he := Measure.eqOn_open_of_ae_eq (μ := volume) (hnil.nil_ae_eq hU) hU hg hc
  exact fun x hx => (he hx).symm

 theorem classical_linearized_negative_divergence_eq_source_of_tested_tensor
    (U : Set (Space n)) (hU : IsOpen U) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0)
    (u : H¹(U)) (v f : Space n → ℝ) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U)
    (hrep : v =ᵐ[SobolevSpace.domainMeasure n U] (wkpBaseCoordinateCLM u : Space n → ℝ))
    (hf : ContinuousOn f U)
    (htest : ∀ φ : TestFunctionOn n U,
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),gradient φ.1.toFun x⟫_ℝ
        ∂SobolevSpace.domainMeasure n U) = ∫ x, f x * φ.1.toFun x ∂SobolevSpace.domainMeasure n U) :
    ∀ x ∈ U, -(∑ i : Fin n, PDE.partialDeriv i
      (fun y => fluxDerivative p (γ y) (a y) (gradient v y) i) x) = f x := by
  have hgrad := smooth_representative_gradient_ae U hU u v (hv.of_le (by simp)) hrep
  apply classical_negative_divergence_eq_source_of_inner_tests U hU
    (fun x => fluxDerivative p (γ x) (a x) (gradient v x))
    ((NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical U hU p γ a hγ ha hne).clm_apply
      (NonlinearRegularity.gradient_contDiffOn_infty U hU v hv)) f hf
  intro φ
  exact (integral_congr_ae (hgrad.mono fun x hx => by rw [hx])).symm.trans (htest φ)

end WeightedCalderon.LinearizedLocal
end
