module
public import ActualSmoothDomainDirichletClosedDataElimination
public import ActualNativeClosedGradientFullHolderZeroScalar
public import FullHolderMatrixWeakSolutionOperator
public import FullHolderZeroMatrixTargetRealization
/-! Genuine full-Holder zero-boundary Dirichlet surjectivity from original smooth-SPD data. Native source/Hessian construction is opaque; SAME scalar jet and actual weak-to-classical matrix equation are then joined. No regularity, trace, onto or inverse certificate is assumed. Codex AI, with attributed native and closed-jet parents. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000

theorem actual_smooth_domain_fullHolder_dirichlet_onto
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (r : Space (m+1) → closure (D.carrier : Set (Space (m+1))))
    (hR : ∀ x∈(D.carrier : Set (Space (m+1))),
      (r x : Space (m+1))=x)
    (γ : ℝ≥0) (hγ0 : 0<γ) (hγ1 : γ<1)
    (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (Ar dAr : Fin (m+1)→Fin (m+1)→
      HolderScalar (closure (D.carrier : Set (Space (m+1)))) (γ : ℝ))
    (hAr : ∀ (i j : Fin (m+1))
      (x : closure (D.carrier : Set (Space (m+1)))),
      holderScalarValue (closure (D.carrier : Set (Space (m+1)))) (Ar i j) x
        =G x i j)
    (hDAr : ∀ (i j : Fin (m+1))
      (x : closure (D.carrier : Set (Space (m+1)))),
      holderScalarValue (closure (D.carrier : Set (Space (m+1)))) (dAr i j) x
        =PDE.partialDeriv i (fun y => G y i j) x) :
    Function.Surjective
      (holderZeroMatrixDivergenceCLM
        (closure (D.carrier : Set (Space (m+1)))) (m+1) r
        (D.carrier : Set (Space (m+1))) D.carrier.isOpen (γ : ℝ)
        {x | (x : Space (m+1))∈frontier (D.carrier : Set (Space (m+1)))}
        Ar dAr) := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  intro target
  apply actual_smooth_domain_dirichlet_closed_data_eliminate D γ hγ0 hγ1 G hG target
  intro A hChart hInv B hB g F0 hg hTarget hF0 U hNative
    Gread Hread hGC hGRead CH hHH hDG
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  have hC1 (i j : Fin (m+1)) : ContDiff ℝ 1 (fun x => G x i j) := by
    have hs : ContDiff ℝ ∞ (fun x => G x i j) := by
      simpa only [contDiffOn_univ] using hG.1 i j
    exact hs.of_le (by norm_num)
  exact exists_holderZeroMatrix_solution_of_scalar_ae_realization
    (closure (D.carrier : Set (Space (m+1)))) (m+1) r
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen (γ : ℝ)
    {x | (x : Space (m+1))∈frontier (D.carrier : Set (Space (m+1)))}
    Ar dAr target
    (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))
    (wkpBaseCoordinateCLM (U : H1SpaceOn (m+1)
      (D.carrier : Set (Space (m+1)))) : Space (m+1)→ℝ)
    (exists_actual_zero_fullHolder2_scalar_of_native_closed_gradient_jet
      (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))
      A r hR U hγ0 hγ1.le Gread Hread hGC hGRead CH hHH hDG)
    (fun f hScalar => holderMatrixDivergenceCLM_eq_target_of_native_weak_source
      (n := m+1) (Ω := (D.carrier : Set (Space (m+1)))) (A := A)
      (fun i => (hChart i).of_le (by norm_num))
      (fun i => (hInv i).of_le (by norm_num))
      r hR (γ : ℝ) Ar dAr (fun i j x => G x i j) hC1 hAr hDAr
      B hB target g hg hTarget F0 hF0
      (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
      hNative f hScalar)

end WeightedCalderon.HolderBanach
end
