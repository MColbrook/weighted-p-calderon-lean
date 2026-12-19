module
public import SmoothClosureAmbientExtension
public import MatrixSourceClassical
public import PDE.Elliptic.Regularity.Global.SmoothBoundary
public import PDE.Elliptic.Regularity.Boundary.GeometricAtlas
public import PDE.Spaces.Sobolev.Calculus.Differentiation.UniformBoundaryData

/-! Actual zero-Dirichlet matrix source solutions are smooth on the whole closure,
and admit ONE compact ambient smooth representative with the genuine classical
source equation. All coefficient/forcing Sobolev orders and actual boundary
charts are constructed from the source data. No smooth solution, residual or
derivative estimate is a supplied certificate.
This is the general-domain residual ingredient for the comparison DN
Poisson-symbol construction.
Codex AI. Reuses PDEAtlas Team's pinned global elliptic
bootstrap and trace-space graphs (Apache-2.0), the actual project Lax-Milgram
matrix inverse and weak-to-classical source proof, and the attributed actual
boundary and compact-germ extension proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Sobolev ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem global_smooth_contDiffUpToBoundary {n : ℕ}
    {Ω : Set (Space n)} (hΩb : Bornology.IsBounded Ω)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiffUpToBoundary k f Ω := by
  refine ⟨(hf.of_le (by simp)).contDiffOn,fun α _ => ?_⟩
  exact (hΩb.isCompact_closure.uniformContinuousOn_of_continuous
    (PDE.contDiff_top_iteratedPartialDeriv hf α).continuous.continuousOn).mono subset_closure

theorem matrixDirichletSource_exists_smooth_on_closure {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j,(A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    ∃ v : Space (m+1) → ℝ,
      ContDiffOn ℝ ∞ v (closure (D.carrier : Set (Space (m+1)))) ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ)).val :
              Space (m+1) → ℝ) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨B,hB,hBi⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_smoothBoundaryAtlas
    D.carrier.isOpen D.bounded
  have haClass (k : ℕ) (i j : Fin (m+1)) :
      ContDiffUpToBoundary k (a i j) (D.carrier : Set (Space (m+1))) :=
    global_smooth_contDiffUpToBoundary D.bounded (a i j) (ha i j) k
  let data : AllOrderPrincipalData B :=
    { chart_smooth := hB
      chart_symm_smooth := hBi
      coefficient := fun x i j => a i j x
      coefficient_smooth := ha
      coefficientSobolev := fun k i j =>
        (haClass (k+1) i j).toWkpSpaceOn D.carrier.isOpen D.bounded ∞
      coefficient_ae := fun k i j =>
        (haClass (k+1) i j).toWkpSpaceOn_base_ae D.carrier.isOpen D.bounded ∞
      forcing := φ
      forcingSobolev := fun k => globalTestFunctionToWkpOn
        (n := m+1) (k := k) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) φ
      forcing_ae := fun k => native_globalTest_base_ae (D.carrier : Set (Space (m+1))) φ k }
  have hDataA : data.coefficientBase 0 = A := by
    funext i j
    apply Lp.ext
    exact (data.coefficient_ae 0 i j).trans (hArep i j).symm
  have hDataF : data.forcingBase 0 =
      nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ := rfl
  let u := matrixDirichletSource (by omega : 0 < m+1) D.bounded A hA
    (nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ)
  have hu : IsWeakDivergenceSolution (data.coefficientBase 0) (data.forcingBase 0) u := by
    rw [hDataA,hDataF]
    exact (isWeakSolution_iff_isWeakDivergenceSolution D.carrier.isOpen A _ u).mp
      (matrixDirichletSource_weak (by omega) D.bounded A hA _)
  exact exists_smoothRepresentativeOnClosure_of_isWeakDivergenceSolution
    B data u hu α hA.1 hElliptic

theorem matrixDirichletSource_exists_compact_smooth_classical_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j,(A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosureO : closure (D.carrier : Set (Space (m+1)))⊆O)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    ∃ v : Space (m+1) → ℝ,ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v⊆O ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ)).val :
              Space (m+1) → ℝ) ∧
      ∀ x∈(D.carrier : Set (Space (m+1))),-(CalderonN.Elliptic.Lop a v x)=φ x := by
  obtain ⟨w,hw,hwae⟩ :=
    matrixDirichletSource_exists_smooth_on_closure D A hA a ha hArep hElliptic φ
  obtain ⟨v,hv,hvc,hvO,hvEq⟩ :=
    InterfaceGluing.exists_compact_ambient_smooth_scalar_on_entire_closure
      D O hO hClosureO w hw
  have hvae : v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
      (wkpBaseCoordinateCLM
        (matrixDirichletSource (by omega) D.bounded A hA
          (nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ)).val :
            Space (m+1) → ℝ) := by
    refine Filter.EventuallyEq.trans ?_ hwae
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hvEq (subset_closure hx)
  refine ⟨v,hv,hvc,hvO,hvae,?_⟩
  exact matrix_weak_representative_classical_source
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen A a
    (fun i j => (ha i j).contDiffOn) hArep
    (nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ)
    (matrixDirichletSource (by omega) D.bounded A hA
      (nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ)).val
    (matrixDirichletSource_interiorWeak D.carrier (by omega) D.bounded A hA _)
    v φ hv.contDiffOn hvae φ.continuous.continuousOn
    (nativeCompactTestSource_ae (D.carrier : Set (Space (m+1))) φ)

end WeightedCalderon.DistributionRegularity
