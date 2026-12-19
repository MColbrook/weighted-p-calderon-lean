module
public import GeneralDomainResidualForcing
public import MatrixGlobalMorreySource
public import MorreyClosureWordEvaluation
public import MorreyJointFamily

/-! Genuine joint parameter/closure smoothness of the actual fixed-matrix
Poisson residual. Every finite-order Sobolev forcing family is constructed
from the same jointly smooth compact-support scalar forcing. Actual
supercritical source lifts and the proved JOINT Morrey theorem identify
the same selected strong representative at every order. The final theorem
constructs that representative, its actual zero boundary and source law;
no parameter smoothness or solution-reading certificate is supplied there.
Codex AI; the attributed genuine PDEAtlas/Mathlib
elliptic/Sobolev/Morrey proofs and OpenAICalderon common-support parameter
calculus, plus the earlier project joint Morrey proof by Codex AI
Codex AI, are reused. No classical DN-symbol expansion yet. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SobolevLift
open CalderonN
open scoped ContDiff Sobolev ENNReal Distributions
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

theorem matrixDirichletSource_parametric_word_joint_smooth
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (f : P × Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hSupp : ∀ t x,x∉K → f (t,x)=0) :
    letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
    ∀ (v : P → Space (m+1) → ℝ),
      (∀ t, ContDiff ℝ ∞ (v t)) →
      (∀ t, v t
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (wkpBaseCoordinateCLM
                (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
                  0 f hf K hK hSupp t))).val : Space (m+1) → ℝ)) →
      ∀ b : List (Fin (m+1)),
        ContDiffOn ℝ ∞
          (fun z : Space (m+1) × P => PDE.iteratedPartialDeriv b (v z.2) z.1)
          (closure (D.carrier : Set (Space (m+1))) ×ˢ (univ : Set P)) := by
  letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
  intro v hv hrep b
  obtain ⟨atlas,hchart,hinv⟩ :=
    D.smoothBoundary.hasContDiffGraphBoundary.exists_smoothBoundaryAtlas
      D.carrier.isOpen D.bounded
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) :=
    atlas.toC1ExtensionAtlas
  let p : ℝ := ((2*(m+1) : ℕ) : ℝ)
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    apply ENNReal.one_le_ofReal.mpr
    dsimp only [p]
    exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
  have hp : ((m+1 : ℕ) : ℝ) < p := by
    dsimp only [p]
    exact_mod_cast (show m+1 < 2*(m+1) by omega)
  have hp1 : 1 < p := by
    dsimp only [p]
    exact_mod_cast (show 1 < 2*(m+1) by omega)
  have hpq := Real.HolderConjugate.conjExponent hp1
  have hbase (q : ℕ) (t : P) :
      (wkpBaseCoordinateCLM
        (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
          q f hf K hK hSupp t) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (fun x => f (t,x)) := by
    simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
      domainSobolevForcingFamily_coordinate_ae (D.carrier : Set (Space (m+1)))
        q f hf K hK hSupp t (baseIndex (m+1) q)
  have hforce (q : ℕ) (t : P) :
      wkpBaseCoordinateCLM
        (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
          q f hf K hK hSupp t) =
      wkpBaseCoordinateCLM
        (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
          0 f hf K hK hSupp t) :=
    Lp.ext ((hbase q t).trans (hbase 0 t).symm)
  apply contDiffOn_infty.mpr
  intro j
  let k := b.length+j
  obtain ⟨L,hL⟩ := exists_matrixDirichletSource_supercritical_lift
    D A hA a ha hArep hElliptic k
  let U := domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
    (k+(m+1)+1) f hf K hK hSupp
  have hU : ContDiff ℝ ∞ U :=
    domainSobolevForcingFamily_contDiff (D.carrier : Set (Space (m+1)))
      (k+(m+1)+1) f hf K hK hSupp
  have hlen : b.reverse.length+j+1 ≤ k+1 := by
    simp only [List.length_reverse]
    dsimp [k]
    omega
  have hj := morreyFamily_joint_contDiffOn_closure hp hpq L
    (univ : Set P) isOpen_univ j b.reverse hlen U hU.contDiffOn
  apply hj.congr
  intro z hz
  have hreading : v z.2
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        baseRepresentative (L (U z.2)) := by
    have hLt := hL (U z.2)
    change baseRepresentative (L (U z.2))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (wkpBaseCoordinateCLM
              (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
                (k+(m+1)+1) f hf K hK hSupp z.2))).val : Space (m+1) → ℝ) at hLt
    rw [hforce] at hLt
    exact (hrep z.2).trans hLt.symm
  exact (morreySourceDerivativeEvaluation_classical_word_closure
    hp hpq b (by dsimp [k]; omega) L (U z.2) (v z.2) (hv z.2)
      hreading z.1 hz.1).symm

theorem exists_matrixDirichletSource_parametric_classical_boundary_residual
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosureO : closure (D.carrier : Set (Space (m+1))) ⊆ O)
    (f : P × Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hSupp : ∀ t x,x∉K → f (t,x)=0) :
    letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
    ∃ v : P → Space (m+1) → ℝ,
      (∀ t, ContDiff ℝ ∞ (v t) ∧ HasCompactSupport (v t) ∧ tsupport (v t) ⊆ O) ∧
      (∀ t, v t
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (wkpBaseCoordinateCLM
                (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
                  0 f hf K hK hSupp t))).val : Space (m+1) → ℝ)) ∧
      (∀ t, ∀ x∈frontier (D.carrier : Set (Space (m+1))),v t x=0) ∧
      (∀ t, ∀ x∈(D.carrier : Set (Space (m+1))),
        -(CalderonN.Elliptic.Lop a (v t) x)=f (t,x)) ∧
      ∀ b : List (Fin (m+1)),
        ContDiffOn ℝ ∞
          (fun z : Space (m+1) × P => PDE.iteratedPartialDeriv b (v z.2) z.1)
          (closure (D.carrier : Set (Space (m+1))) ×ˢ (univ : Set P)) := by
  letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
  let φ (t : P) : 𝓓((⊤ : Opens (Space (m+1))),ℝ) :=
    ⟨fun x => f (t,x),hf.comp (contDiff_const.prodMk contDiff_id),
      SpatialJetFields.hasCompactSupport_spatial_slice f K hK hSupp t,
      subset_univ _⟩
  have hφforce (t : P) :
      nativeCompactTestSource (D.carrier : Set (Space (m+1))) (φ t) =
        wkpBaseCoordinateCLM
          (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
            0 f hf K hK hSupp t) := by
    apply Lp.ext
    have h0 := domainSobolevForcingFamily_coordinate_ae
      (D.carrier : Set (Space (m+1))) 0 f hf K hK hSupp t (baseIndex (m+1) 0)
    have h0' : (wkpBaseCoordinateCLM
        (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
          0 f hf K hK hSupp t) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (φ t : Space (m+1) → ℝ) := by
      have h0'' : (wkpBaseCoordinateCLM
          (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
            0 f hf K hK hSupp t) : Space (m+1) → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            (fun x => f (t,x)) := by
        simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,
          baseIndex_toList,PDE.iteratedPartialDeriv] using h0
      filter_upwards [h0''] with x hx
      exact hx.trans (show f (t,x) = (φ t : Space (m+1) → ℝ) x from rfl)
    exact (nativeCompactTestSource_ae (D.carrier : Set (Space (m+1))) (φ t)).trans h0'.symm
  have hex (t : P) := matrixDirichletSource_exists_compact_smooth_zero_boundary_source
    D A hA a ha hArep hElliptic O hO hClosureO (φ t)
  choose v hv hvc hvO hrep hzero hPDE using hex
  have hrep' (t : P) : v t
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (wkpBaseCoordinateCLM
              (domainSobolevForcingFamily (D.carrier : Set (Space (m+1)))
                0 f hf K hK hSupp t))).val : Space (m+1) → ℝ) := by
    have h := hrep t
    rw [hφforce] at h
    exact h
  exact ⟨v,fun t => ⟨hv t,hvc t,hvO t⟩,hrep',hzero,hPDE,
    matrixDirichletSource_parametric_word_joint_smooth
      D A hA a ha hArep hElliptic f hf K hK hSupp v hv hrep'⟩

end WeightedCalderon.DistributionRegularity
