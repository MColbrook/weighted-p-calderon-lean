module
public import MatrixParametricBoundaryWordJets
public import MultilinearCoordinateReadout
public import DomainRestrictedForcingJets
public import MatrixParametricBoundaryJets

/-! TRUE all-order mixed parameter/spatial Frechet jets of the actual
general-domain Poisson correction. Actual finite coordinate reconstruction
gives joint closure smoothness in the standard multilinear-map norm.
The constructed bounded coordinate-word estimates then bound every mixed
jet, with ONE constant before ALL residual families, states and parameters.
No surrogate jet, inverse estimate or symbol-expansion certificate is input.
Codex AI; attributed checked Sobolev/Morrey source
and common-support parameter calculus plus Mathlib finite-dimensional
continuous reconstruction and multilinear operator norms reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance (priority := 1500) domainRestrictedReconstructionOperatorNorm (k : ℕ) :
    NormedAddCommGroup (((Fin k → Fin (m+1)) → ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Space (m+1)) ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem matrixDirichletSource_boundary_word_all_parameter_jets_on_domain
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
          (∀ j≤N, ∀ l≤b.length+(m+1)+1, ∀ x∈(D.carrier : Set (Space (m+1))),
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
    domainSobolevForcingFamily_all_parameter_jets_on_domain
      (P := P) (D.carrier : Set (Space (m+1))) D.carrier.isOpen.measurableSet q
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


theorem matrixDirichletSource_boundary_all_mixed_jets_on_domain
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (k : ℕ) :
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
          (∀ j≤N, ∀ l≤k+(m+1)+1, ∀ x∈(D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ l (fun z => f (s,z)) x) t‖ ≤ M) →
          ∀ j≤N, ∀ x∈closure (D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ k (v s) x) t‖ ≤ C*M := by
  letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
  have hwords (q : Fin k → Fin (m+1)) :=
    matrixDirichletSource_boundary_word_all_parameter_jets_on_domain
      (P := P) D A hA a ha hArep hElliptic (List.ofFn q)
  choose C hC hBound using hwords
  obtain ⟨S,hS⟩ := exists_multilinearCoordinateReconstruction (n := m+1) (k := k)
  let B := ∑ q : Fin k → Fin (m+1), C q
  have hB : 0 ≤ B := Finset.sum_nonneg fun q _ => hC q
  refine ⟨‖S‖*B,mul_nonneg (norm_nonneg _) hB,?_⟩
  intro f hf K hK hSupp v hv hrep t N M hM hResidual j hj x hx
  let F := fun s : P => iteratedFDeriv ℝ k (v s) x
  have hF : ContDiff ℝ ∞ F := by
    have hJoint := matrixDirichletSource_parametric_standard_jet_joint_smooth
      D A hA a ha hArep hElliptic f hf K hK hSupp v hv hrep k
    apply contDiffOn_univ.mp
    exact hJoint.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun s _ => ⟨hx,mem_univ s⟩)
  let Fj := iteratedFDeriv ℝ j F t
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg (norm_nonneg S) hB) hM)
  intro w
  have hR : ‖multilinearCoordinateReadoutCLM (Fj w)‖ ≤
      B*M*(∏ i, ‖w i‖) := by
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg hB hM)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
    intro q
    let eval := actualMultilinearPointCLM
      (fun i => EuclideanSpace.single (q i) (1 : ℝ))
    have he : eval ∘ F =
        (fun s : P => PDE.iteratedPartialDeriv (List.ofFn q) (v s) x) :=
      funext fun s => iteratedFDeriv_coordinate_eq_word (v s) (hv s) q x
    have hd := eval.iteratedFDeriv_comp_left (x := t) hF.contDiffAt
      (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    rw [he] at hd
    have hpoint : multilinearCoordinateReadoutCLM (Fj w) q =
        iteratedFDeriv ℝ j
          (fun s : P => PDE.iteratedPartialDeriv (List.ofFn q) (v s) x) t w :=
      (congrArg (fun T => T w) hd).symm
    rw [hpoint]
    have hb := hBound q f hf K hK hSupp v hv hrep t N M hM
      (by simpa only [List.length_ofFn] using hResidual) j hj x hx
    have hCB : C q ≤ B := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ q)
    calc
      _ ≤ ‖iteratedFDeriv ℝ j
          (fun s : P => PDE.iteratedPartialDeriv (List.ofFn q) (v s) x) t‖ *
            ∏ i, ‖w i‖ := ContinuousMultilinearMap.le_opNorm _ w
      _ ≤ (C q*M)*∏ i, ‖w i‖ :=
        mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ ≤ B*M*∏ i, ‖w i‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB hM)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc
    ‖Fj w‖ = ‖S (multilinearCoordinateReadoutCLM (Fj w))‖ := by rw [hS]
    _ ≤ ‖S‖*‖multilinearCoordinateReadoutCLM (Fj w)‖ := S.le_opNorm _
    _ ≤ ‖S‖*(B*M*(∏ i, ‖w i‖)) :=
      mul_le_mul_of_nonneg_left hR (norm_nonneg S)
    _ = (‖S‖*B*M)*(∏ i, ‖w i‖) := by ring


end WeightedCalderon.DistributionRegularity
