module
public import ActualSmoothDomainFullHolderDirichletOnto
public import FullHolderMatrixDivergenceKernel
public import FullHolderZeroMatrixBanachInverse
public import ActualSmoothDomainAtlasElimination
public import ActualSmoothHolderNativeMatrixReadings
/-! ONE genuine continuous linear Dirichlet inverse for the actual full C2,gamma zero-frontier matrix operator and FULL C0,gamma target. Native coefficients and ellipticity are constructed from the smooth SPD field; actual kernel and onto theorems feed pinned Mathlib Banach open mapping. No inverse, kernel, Schauder or regularity certificate is assumed. Exact coefficient readings are constructed by ActualSmoothHolderMatrixReadings. Codex AI; original-data Hessian, Physical native kernel, and Mathlib Banach proofs reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_smooth_domain_fullHolder_dirichlet_isInvertible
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
    (holderZeroMatrixDivergenceCLM
        (closure (D.carrier : Set (Space (m+1)))) (m+1) r
        (D.carrier : Set (Space (m+1))) D.carrier.isOpen (γ : ℝ)
        {x | (x : Space (m+1))∈frontier (D.carrier : Set (Space (m+1)))}
        Ar dAr).IsInvertible := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  apply GreenSource.actual_smooth_domain_with_constructed_atlas D
  intro A hChart hInv
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  apply actual_smooth_holder_native_matrix_readings_eliminate D r hR
    (γ : ℝ) G hG Ar dAr hAr hDAr
  intro WA κ hRead hDRead hUE
  exact holderZeroMatrixDivergenceCLM_isInvertible_of_bijective
    (closure (D.carrier : Set (Space (m+1)))) (m+1) r
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen (γ : ℝ)
    {x | (x : Space (m+1))∈frontier (D.carrier : Set (Space (m+1)))}
    Ar dAr
    (holderZeroMatrixDivergenceCLM_injective
      (m := m) (Ω := (D.carrier : Set (Space (m+1)))) (hΩ := A)
      r hR (γ : ℝ) Ar dAr WA hRead hDRead hUE)
    (actual_smooth_domain_fullHolder_dirichlet_onto D r hR
      γ hγ0 hγ1 G hG Ar dAr hAr hDAr)

end WeightedCalderon.HolderBanach
end
