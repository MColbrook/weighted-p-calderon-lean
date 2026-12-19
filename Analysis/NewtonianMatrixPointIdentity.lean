module
public import NewtonianQuadraticDefectZero
public import ScalarMatrixIdentityPerturbation
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.NewtonianDistribution
import Mathlib.Tactic

/-! Genuine n>=3 Newtonian variable-coefficient point law. The flat negative
Laplacian delta law and the proved zero quadratic-coefficient defect construct
the exact point source plus the actual locally integrable divergence residual.
No point-source or Green/asymptotic certificate is assumed.
Codex AI; attributed PDEAtlas Newtonian and native tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace PotentialTheory
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem newtonian_quadratic_matrix_compact_point_identity
    (hn : 3≤n) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x=a j i x)
    (R B : ℝ) (hR : 0<R) (hB : 0≤B)
    (hVal : ∀ x∈ball (0 : E) R,∀ i j,|a i j x|≤B*‖x‖^2)
    (hDer : ∀ x∈ball (0 : E) R,∀ k i j,|PDE.partialDeriv k (a i j) x|≤B*‖x‖)
    (phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ)) :
    (∫ x,fundamentalSolution n x*
      scalarMatrixNegativeDivergence
        (fun i j y => (if i=j then (1 : ℝ) else 0)+a i j y) phi x)=
      phi 0+∫ x,newtonianCoefficientResidual a x*phi x := by
  let Ω : Opens E := ⟨ball (0 : E) R,isOpen_ball⟩
  letI : Fact (0<n) := ⟨by omega⟩
  have hPhi : LocallyIntegrableOn (fundamentalSolution n) (Ω : Set E) :=
    (locallyIntegrable_fundamentalSolution n).locallyIntegrableOn _
  have hRes := (newtonian_residual_integrable_and_quadratic_mass
    hn a ha R B hR hB hVal hDer).1
  have hDefect := newtonianMatrixDefect_eq_zero_of_quadratic_coefficients
    hn a ha hs R B hR hB hVal hDer
  have hAction := congrArg (fun D : 𝓓'(Ω,ℝ) => D phi) hDefect
  change Distribution.ofFun Ω (fundamentalSolution n) (volume.restrict (Ω : Set E)) ⊤
      (nativeLocalMatrixOperatorCLM (show 0<n by omega) Ω a
        (fun i j => (ha i j).contDiffOn) phi)-
    Distribution.ofFun Ω (newtonianCoefficientResidual a)
      (volume.restrict (Ω : Set E)) ⊤ phi=0 at hAction
  rw [native_global_matrix_function_action (show 0<n by omega) Ω a ha
    (fundamentalSolution n) hPhi,
    native_ofFun_action_eq_global_integral Ω (newtonianCoefficientResidual a) hRes] at hAction
  have hPerturbation : (∫ x,fundamentalSolution n x*
      scalarMatrixNegativeDivergence a phi x)=
      ∫ x,newtonianCoefficientResidual a x*phi x := sub_eq_zero.mp hAction
  let phi2 : TestFunction Ω ℝ 2 := TestFunction.monoCLM ℝ phi
  have he2 : (phi2 : E → ℝ)=(phi : E → ℝ) := by simp [phi2,Ω]
  have hFlat := PotentialTheory.Newtonian.integral_fundamentalSolution_mul_laplacian hn phi2
  rw [he2] at hFlat
  have hFlatInt : Integrable (fun x => fundamentalSolution n x*(-PDE.laplacian (phi : E → ℝ) x)) := by
    have ht := contDiff_scalarMatrixNegativeDivergence
      (fun i j (_ : E) => if i=j then (1 : ℝ) else 0)
      (fun _ _ => contDiff_const) phi phi.contDiff
    have hc := hasCompactSupport_scalarMatrixNegativeDivergence
      (fun i j (_ : E) => if i=j then (1 : ℝ) else 0) phi phi.hasCompactSupport
    have hi := (locallyIntegrable_fundamentalSolution n).integrable_smul_right_of_hasCompactSupport ht.continuous hc
    simpa only [smul_eq_mul,mul_comm,scalarMatrixNegativeDivergence_identity] using hi
  have hPerturbationInt : Integrable (fun x => fundamentalSolution n x*
      scalarMatrixNegativeDivergence a phi x) := by
    have hi := (locallyIntegrable_fundamentalSolution n).integrable_smul_right_of_hasCompactSupport
        (contDiff_scalarMatrixNegativeDivergence a ha phi phi.contDiff).continuous
        (hasCompactSupport_scalarMatrixNegativeDivergence a phi phi.hasCompactSupport)
    simpa only [smul_eq_mul,mul_comm] using hi
  have hFlatNegative : (∫ x,fundamentalSolution n x*(-PDE.laplacian (phi : E → ℝ) x))=phi 0 := by
    simp_rw [mul_neg]
    rw [integral_neg,hFlat]
    ring
  calc
    _ = (∫ x,fundamentalSolution n x*(-PDE.laplacian (phi : E → ℝ) x))+
        ∫ x,fundamentalSolution n x*scalarMatrixNegativeDivergence a phi x := by
      simp_rw [scalarMatrixNegativeDivergence_identity_add a ha phi phi.contDiff,mul_add]
      exact integral_add hFlatInt hPerturbationInt
    _ =_ := by rw [hFlatNegative,hPerturbation]

end WeightedCalderon.DistributionRegularity
