module
public import MatrixParametricBoundaryRegularity
public import MatrixGlobalBoundaryWordEvaluation

/-! Uniform ALL parameter-jet bounds of genuine boundary coordinate words
of the actual Poisson residual. The actual fixed-matrix inverse is linear:
the constructed bounded boundary-word map commutes with every parameter
derivative. ONE constant precedes every smooth common-support forcing
family, selected representative, parameter point and derivative order.
The hypotheses on a selected reading are discharged by the constructed
parametric strong residual theorem; no parameter derivative is an input.
Codex AI; attributed pinned parameter-jet CLM
calculus, genuine graph forcing lifts and actual boundary Morrey readouts reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩

theorem matrixDirichletSource_boundary_word_all_parameter_jets
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (b : List (Fin (m+1))) :
    letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : P × Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
        (K : Set (Space (m+1))) (hK : IsCompact K)
        (hSupp : ∀ t x,x∉K → f (t,x)=0)
        (v : P → Space (m+1) → ℝ),
        (∀ t, ContDiff ℝ ∞ (v t)) →
        (∀ t, v t
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            (wkpBaseCoordinateCLM
              (matrixDirichletSource (by omega) D.bounded A hA
                (wkpBaseCoordinateCLM
                  (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
                    0 f hf K hK hSupp t))).val : Space (m+1) → ℝ)) →
        ∀ (t : P) (N : ℕ) (M : ℝ), 0 ≤ M →
          (∀ j≤N, ∀ l≤b.length+(m+1)+1, ∀ x,
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ l (fun z => f (s,z)) x) t‖ ≤ M) →
          ∀ j≤N, ∀ x∈closure (D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => PDE.iteratedPartialDeriv b (v s) x) t‖ ≤ C*M := by
  letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
  let q := b.length+(m+1)+1
  obtain ⟨J,CJ,hCJ,hJ,hEval⟩ :=
    exists_matrixDirichletSource_boundary_word_evaluation
      D A hA a ha hArep hElliptic b
  obtain ⟨CF,hCF,hFBound⟩ :=
    domainSobolevForcingFamily_all_parameter_jets
      (P := P) (D.carrier : Set (Space (m+1))) q
  refine ⟨CJ*CF,mul_nonneg hCJ.le hCF,?_⟩
  intro f hf K hK hSupp v hv hrep t N M hM hResidual j hj x hx
  let F := domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
    q f hf K hK hSupp
  have hF : ContDiff ℝ ∞ F :=
    domainSobolevForcingFamily_contDiff (D.carrier : Set (Space (m+1)))
      q f hf K hK hSupp
  have hbase (r : ℕ) (s : P) :
      (wkpBaseCoordinateCLM
        (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
          r f hf K hK hSupp s) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (fun z => f (s,z)) := by
    simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
      domainSobolevForcingFamily_coordinate_ae (D.carrier : Set (Space (m+1)))
        r f hf K hK hSupp s (baseIndex (m+1) r)
  have hforce (s : P) :
      wkpBaseCoordinateCLM (F s) =
      wkpBaseCoordinateCLM
        (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
          0 f hf K hK hSupp s) :=
    Lp.ext ((hbase q s).trans (hbase 0 s).symm)
  have he : (fun s : P => PDE.iteratedPartialDeriv b (v s) x) = (J x) ∘ F := by
    funext s
    have hsrep : v s
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (wkpBaseCoordinateCLM (F s))).val : Space (m+1) → ℝ) := by
      rw [hforce]
      exact hrep s
    exact (hEval (F s) (v s) (hv s) hsrep x hx).symm
  have hforcing : ‖iteratedFDeriv ℝ j F t‖ ≤ CF*M :=
    hFBound f hf K hK hSupp t N M hM hResidual j hj
  rw [he]
  calc
    _ ≤ ‖J x‖ * ‖iteratedFDeriv ℝ j F t‖ :=
      (J x).norm_iteratedFDeriv_comp_left hF.contDiffAt
        (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    _ ≤ CJ * (CF*M) :=
      mul_le_mul (hJ x) hforcing (norm_nonneg _) hCJ.le
    _ = (CJ*CF)*M := by ring

end WeightedCalderon.DistributionRegularity
