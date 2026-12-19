module
public import ParametricMatrixBoundaryForcing
public import ParametricSpatialJets
public import DomainRestrictedClassicalResidual
public import ActualSmoothMatrixEllipticity
public import Proof.CalderonN.SmoothStrongBallEstimates

/-! Actual general-domain comparison Poisson families. The genuine matrix
negative-divergence forcing is constructed from each true compact smooth trial.
The actual zero-Dirichlet inverse constructs the correction, and subtraction
gives the SAME canonical physical matrix Dirichlet state as an actual compact
smooth scalar, with zero classical divergence and the exact entire-boundary
datum. All spatial jets are jointly smooth through the physical closure;
the correction has the proved all-order mixed estimates.
No Poisson solution, residual, boundary-jet or symbol certificate is assumed.
Codex AI. Reuses the attributed actual physical
matrix-load/Dirichlet state, checked general-domain residual and pinned
OpenAICalderon literal negative-divergence linearity proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open scoped ContDiff Sobolev ENNReal Distributions Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩

theorem exists_actual_parametric_matrix_poisson_family_on_domain
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => G x i j) α)
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosureO : closure (D.carrier : Set (Space (m+1))) ⊆ O) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (τ : P × Space (m+1) → ℝ) (hτ : ContDiff ℝ ∞ τ)
        (K : Set (Space (m+1))) (hK : IsCompact K)
        (hSupp : ∀ t x,x∉K → τ (t,x)=0),
      ∃ (v : P → Space (m+1) → ℝ)
        (ψ : P → 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
        (∀ t, ContDiff ℝ ∞ (v t) ∧ HasCompactSupport (v t) ∧ tsupport (v t) ⊆ O) ∧
        (∀ t x, ψ t x=τ (t,x)-v t x) ∧
        (∀ t, compactBoundaryLift D (ψ t)=
          matrixBoundaryDirichletState D G hG hA
            (compactParametricBoundaryTest τ hτ K hK hSupp t)) ∧
        (∀ t, ∀ x∈frontier (D.carrier : Set (Space (m+1))),ψ t x=τ (t,x)) ∧
        (∀ t, ∀ x∈(D.carrier : Set (Space (m+1))),
          CalderonN.Elliptic.Lop (fun i j x => G x i j) (ψ t).toFun x=0) ∧
        (∀ k, ContDiffOn ℝ ∞
          (fun z : Space (m+1) × P => iteratedFDeriv ℝ k (ψ z.2).toFun z.1)
          (closure (D.carrier : Set (Space (m+1))) ×ˢ (univ : Set P))) ∧
        ∀ (k N : ℕ) (t : P) (M : ℝ), 0 ≤ M →
          (∀ j≤N, ∀ l≤k+(m+1)+1, ∀ x∈(D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ l
                (fun y => matrixBoundaryForcing G hG
                  (compactParametricBoundaryTest τ hτ K hK hSupp s) y) x) t‖ ≤ M) →
          ∀ j≤N, ∀ x∈closure (D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ k (v s) x) t‖ ≤ C k*M := by
  letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  let a := fun i j x => G x i j
  have ha : ∀ i j, ContDiff ℝ ∞ (a i j) :=
    fun i j => contDiffOn_univ.mp (hG.1 i j)
  have hArep : ∀ i j, (A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j :=
    fun i j => globalSmoothTensorGraph_base_ae D G hG 1 i j
  obtain ⟨C,hC,hSolve⟩ := exists_uniform_parametric_classical_boundary_residual_on_domain
    (P := P) D A hA a ha hArep hElliptic O hO hClosureO
  refine ⟨C,hC,?_⟩
  intro τ hτ K hK hSupp
  let φ := compactParametricBoundaryTest τ hτ K hK hSupp
  let f := fun z : P × Space (m+1) => matrixBoundaryForcing G hG (φ z.1) z.2
  have hf : ContDiff ℝ ∞ f :=
    compactParametricBoundaryForcing_joint_smooth G hG τ hτ K hK hSupp
  have hSuppF : ∀ t x,x∉K → f (t,x)=0 :=
    compactParametricBoundaryForcing_support G hG τ hτ K hK hSupp
  obtain ⟨v,hv,hrep,hzero,hPDE,hjets,hBound⟩ := hSolve f hf K hK hSuppF
  let ψ : P → 𝓓((⊤ : Opens (Space (m+1))),ℝ) := fun t =>
    φ t - ⟨v t,(hv t).1,(hv t).2.1,subset_univ _⟩
  have hψ (t : P) (x : Space (m+1)) : ψ t x=τ (t,x)-v t x := rfl
  have hForce (t : P) :
      wkpBaseCoordinateCLM
        (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
          0 f hf K hK hSuppF t) =
        matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG (φ t) := by
    apply Lp.ext
    have hb := domainSobolevForcingFamily_coordinate_ae
      (D.carrier : Set (Space (m+1))) 0 f hf K hK hSuppF t (baseIndex (m+1) 0)
    have hb' : (wkpBaseCoordinateCLM
        (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
          0 f hf K hK hSuppF t) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (fun x => f (t,x)) := by
      simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,
        baseIndex_toList,PDE.iteratedPartialDeriv] using hb
    exact hb'.trans
      (matrixBoundaryForcingLp_ae (D.carrier : Set (Space (m+1))) G hG (φ t)).symm
  have hrep' (t : P) : v t
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG (φ t))).val :
              Space (m+1) → ℝ) := by
    have H := hrep t
    rw [hForce] at H
    exact H
  have hState (t : P) : compactBoundaryLift D (ψ t)=
      matrixBoundaryDirichletState D G hG hA (φ t) := by
    apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
    apply Lp.ext
    change (wkpBaseCoordinateCLM (compactBoundaryLift D (ψ t)) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM
          (compactBoundaryLift D (φ t) -
            (matrixDirichletSource (by omega) D.bounded A hA
              (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG (φ t))).val) :
                Space (m+1) → ℝ)
    rw [map_sub]
    filter_upwards [compactBoundaryLift_base_ae D (ψ t),
      compactBoundaryLift_base_ae D (φ t),hrep' t,
      Lp.coeFn_sub (wkpBaseCoordinateCLM (compactBoundaryLift D (φ t)))
        (wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG (φ t))).val)]
      with x hψx hφx hvx hsub
    rw [hψx,hsub,Pi.sub_apply,hφx,←hvx]
    exact hψ t x
  have hGs : ContDiff ℝ ∞ G :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiffOn_univ.mp (hG.1 i j)
  refine ⟨v,ψ,hv,hψ,hState,?_,?_,?_,hBound⟩
  · intro t x hx
    rw [hψ,hzero t x hx,sub_zero]
  · intro t x hx
    have H := CalderonN.negativeBallDivergence_sub_solution hGs
      ⟨(φ t).toFun,(φ t).contDiff⟩ ⟨v t,(hv t).1⟩ x
    change -(CalderonN.Elliptic.Lop a (ψ t).toFun x)=
      -(CalderonN.Elliptic.Lop a (φ t).toFun x)-
        -(CalderonN.Elliptic.Lop a (v t) x) at H
    rw [hPDE t x hx,←matrixBoundaryForcing_eq_negativeLop G hG (φ t) x,sub_self] at H
    exact neg_eq_zero.mp H
  · intro k
    have hτj := (contDiff_parametric_standard_spatial_jet τ hτ k).comp
      (contDiff_snd.prodMk contDiff_fst)
    apply (hτj.contDiffOn.sub (hjets k)).congr
    intro z _
    exact fun_iteratedFDeriv_sub_apply
      ((φ z.2).contDiff.contDiffAt.of_le (by simp))
      ((hv z.2).1.contDiffAt.of_le (by simp))

theorem exists_source_parametric_matrix_poisson_family_on_domain
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosureO : closure (D.carrier : Set (Space (m+1))) ⊆ O) :
    ∃ (α : ℝ)
      (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α),
      (∀ x∈(D.carrier : Set (Space (m+1))),MatrixEllipticLowerBound (G x) α) ∧
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (τ : P × Space (m+1) → ℝ) (hτ : ContDiff ℝ ∞ τ)
        (K : Set (Space (m+1))) (hK : IsCompact K)
        (hSupp : ∀ t x,x∉K → τ (t,x)=0),
      ∃ (v : P → Space (m+1) → ℝ)
        (ψ : P → 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
        (∀ t, ContDiff ℝ ∞ (v t) ∧ HasCompactSupport (v t) ∧ tsupport (v t) ⊆ O) ∧
        (∀ t x, ψ t x=τ (t,x)-v t x) ∧
        (∀ t, compactBoundaryLift D (ψ t)=
          matrixBoundaryDirichletState D G hG hA
            (compactParametricBoundaryTest τ hτ K hK hSupp t)) ∧
        (∀ t, ∀ x∈frontier (D.carrier : Set (Space (m+1))),ψ t x=τ (t,x)) ∧
        (∀ t, ∀ x∈(D.carrier : Set (Space (m+1))),
          CalderonN.Elliptic.Lop (fun i j x => G x i j) (ψ t).toFun x=0) ∧
        (∀ k, ContDiffOn ℝ ∞
          (fun z : Space (m+1) × P => iteratedFDeriv ℝ k (ψ z.2).toFun z.1)
          (closure (D.carrier : Set (Space (m+1))) ×ˢ (univ : Set P))) ∧
        ∀ (k N : ℕ) (t : P) (M : ℝ), 0 ≤ M →
          (∀ j≤N, ∀ l≤k+(m+1)+1, ∀ x∈(D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ l
                (fun y => matrixBoundaryForcing G hG
                  (compactParametricBoundaryTest τ hτ K hK hSupp s) y) x) t‖ ≤ M) →
          ∀ j≤N, ∀ x∈closure (D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ k (v s) x) t‖ ≤ C k*M := by
  obtain ⟨α,hA,hPoint⟩ := exists_actual_smoothMatrix_shared_ellipticity D G hG
  exact ⟨α,hA,hPoint,
    exists_actual_parametric_matrix_poisson_family_on_domain D G hG hA hPoint O hO hClosureO⟩


end WeightedCalderon.DistributionRegularity
