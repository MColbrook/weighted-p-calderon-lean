module
public import ActualSmoothDomainScalarHessianPrescribedExponent
public import ActualSmoothSPDNativeW1Matrix
public import ActualHolderScalarNativeSource
public import MatrixAnnularSobolev
/-! Original Dirichlet data construct the genuine native state, continuous
target reading and SAME-exponent closed gradient/Hessian before invoking an
arbitrary propositional consumer. No Full2 operations occur in this native
construction. The consumer is an elimination interface, not a regularity,
PDE or existence certificate in the final theorem. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_smooth_domain_dirichlet_closed_data_eliminate
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (γ : ℝ≥0) (hγ0 : 0<γ) (hγ1 : γ<1)
    (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (target : HolderScalar (closure (D.carrier : Set (Space (m+1)))) (γ : ℝ))
    (P : Prop)
    (h : ∀ (A : Boundary.C1ExtensionAtlas (m+1)
        (D.carrier : Set (Space (m+1)))),
      (∀ i,ContDiff ℝ ∞ (A.chart i)) →
      (∀ i,ContDiff ℝ ∞ (A.chart i).symm) →
      ∀ (B : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞
          (D.carrier : Set (Space (m+1)))),
      (∀ i j,(B i j : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => G x i j) →
      ∀ (g : Space (m+1)→ℝ) (F0 : DerivLp (m+1) 2
          (D.carrier : Set (Space (m+1)))),
      Continuous g →
      (∀ x : closure (D.carrier : Set (Space (m+1))),
        g x=holderScalarValue (closure (D.carrier : Set (Space (m+1)))) target x) →
      ((F0 : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] g) →
      ∀ U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      IsInteriorWeakDivergenceSolution B (-F0)
        (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) →
      ∀ (Gread : Fin (m+1)→Space (m+1)→ℝ)
        (Hread : Fin (m+1)→Fin (m+1)→Space (m+1)→ℝ),
      (∀ i,ContinuousOn (Gread i) (closure (D.carrier : Set (Space (m+1))))) →
      (∀ i,Gread i
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] derivCoordCLM i U) →
      ∀ CH : ℝ≥0,
      (∀ i j,HolderOnWith CH γ (Hread i j)
        (closure (D.carrier : Set (Space (m+1))))) →
      (∀ i,∀ x∈(D.carrier : Set (Space (m+1))),
        HasFDerivAt (Gread i)
          (∑ j : Fin (m+1),Hread i j x •
            (EuclideanSpace.proj j : Space (m+1)→L[ℝ] ℝ)) x) →
      P) : P := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨A,hChart,hInv⟩ := GreenSource.exists_smooth_physical_boundary_atlas D
  obtain ⟨WA,κ,hκ,hBase,hFirst,hUE⟩ :=
    exists_actual_smooth_SPD_native_W1_matrix D.carrier.isOpen D.bounded G hG
  let B := fun i j => wkpBaseCoordinateCLM (WA i j)
  have hB (i j : Fin (m+1)) :
      (B i j : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => G x i j := hBase i j
  obtain ⟨g,F0,hg,hTarget,hF0,hHolder⟩ :=
    exists_actual_holderScalar_native_source D.carrier.isOpen D.bounded γ target
  have hNeg : ((-F0 : DerivLp (m+1) 2
        (D.carrier : Set (Space (m+1)))) : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => -g x := by
    filter_upwards [Lp.coeFn_neg F0,hF0] with x hn hf
    exact hn.trans (congrArg Neg.neg hf)
  have hNegHolder : HolderOnWith ‖target‖₊ γ (fun x => -g x)
      (closure (D.carrier : Set (Space (m+1)))) := by
    intro x hx y hy
    simpa only [edist_neg_neg] using hHolder x hx y hy
  generalize hU : GreenSource.matrixDirichletSource
    (Nat.succ_pos m) D.bounded B hUE (-F0)=U
  have hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V
        =⟪-F0,baseCoordCLM V⟫_ℝ := by
    intro V
    have hh := GreenSource.matrixDirichletSource_weak
      (Nat.succ_pos m) D.bounded B hUE (-F0) V
    rw [hU] at hh
    exact hh.trans (loadFunctional_apply _ _)
  obtain ⟨CG,CH,Gread,Hread,hGC,hGH,hGRead,hHC,hHH,hGC1,hDG⟩ :=
    exists_actual_smooth_domain_scalar_closed_hessian_prescribed_exponent
      D univ isOpen_univ (subset_univ _) G hG B hB U (-F0)
      (fun x => -g x) hNeg hγ0 hγ1 hNegHolder hWeak
  have hNative := WeightedCalderon.DistributionRegularity.matrixDirichletSource_interiorWeak
    D.carrier (Nat.succ_pos m) D.bounded B hUE (-F0)
  rw [hU] at hNative
  exact h A hChart hInv B hB g F0 hg hTarget hF0 U hNative
    Gread Hread hGC hGRead CH hHH hDG

end WeightedCalderon.HolderBanach
end
