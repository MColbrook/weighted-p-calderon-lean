module
public import MatrixSourcePointwiseBoundary
public import MatrixBoundaryResidualJets

/-! A genuine strong zero-Dirichlet residual solver on the actual smooth
bounded manuscript domain, with ALL standard boundary Frechet-jet estimates.
The real Lax-Milgram inverse, all-order boundary elliptic regularity,
actual trace kernel and compact ambient extension construct ONE global
smooth representative for each forcing. A family of norm constants is
fixed BEFORE every forcing; the SAME representative satisfies every order.
No source, boundary-zero, residual or jet certificate is assumed.
Codex AI; attributed pinned PDEAtlas boundary
regularity/trace/Sobolev/Morrey proofs, Mathlib multilinear norms and the
previous project matrix inverse and finite coordinate estimates reused.
This is a comparison-Poisson construction, not yet a classical DN-symbol
expansion or the whole Corollary 2.2. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Sobolev ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_matrixDirichletSource_classical_boundary_residual {m : ℕ}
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
    (hClosureO : closure (D.carrier : Set (Space (m+1))) ⊆ O) :
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      ∃ v : Space (m+1) → ℝ,
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O ∧
        v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ)).val :
                Space (m+1) → ℝ) ∧
        (∀ x∈frontier (D.carrier : Set (Space (m+1))),v x=0) ∧
        (∀ x∈(D.carrier : Set (Space (m+1))),
          -(CalderonN.Elliptic.Lop a v x)=φ x) ∧
        ∀ k, ∀ x∈closure (D.carrier : Set (Space (m+1))),
          ‖iteratedFDeriv ℝ k v x‖ ≤ C k *
            ‖globalTestFunctionToWkpOn (n := m+1) (k := k+(m+1)+1)
              (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) φ‖ := by
  choose C hC hbound using
    (fun k => exists_matrixDirichletSource_boundary_jet_bound
      D A hA a ha hArep hElliptic k)
  refine ⟨C,hC,?_⟩
  intro φ
  obtain ⟨v,hv,hvc,hvO,hrep,hzero,hPDE⟩ :=
    matrixDirichletSource_exists_compact_smooth_zero_boundary_source
      D A hA a ha hArep hElliptic O hO hClosureO φ
  refine ⟨v,hv,hvc,hvO,hrep,hzero,hPDE,?_⟩
  intro k x hx
  let F := globalTestFunctionToWkpOn (n := m+1) (k := k+(m+1)+1)
    (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) φ
  have hF : wkpBaseCoordinateCLM F =
      nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ := by
    apply Lp.ext
    exact (native_globalTest_base_ae
      (D.carrier : Set (Space (m+1))) φ (k+(m+1)+1)).trans
      (nativeCompactTestSource_ae (D.carrier : Set (Space (m+1))) φ).symm
  apply hbound k F v hv ?_ x hx
  rw [hF]
  exact hrep

end WeightedCalderon.DistributionRegularity
