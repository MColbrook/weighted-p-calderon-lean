module
public import MatrixParametricBoundaryJets
public import DomainRestrictedBoundaryResidualJets

/-! The actual general-domain fixed-coefficient parametric residual solver.
ONE family C(k) is fixed before EVERY jointly smooth compact-support forcing
family. ONE selected v(t) has actual global smoothness and prescribed compact
ambient support, zero values on the ENTIRE physical frontier, the genuine
negative-divergence source equation, actual native inverse identity, joint
closure smoothness of EVERY standard spatial jet, and ALL mixed jet bounds.
No reading, residual, parameter smoothness or estimate certificate is assumed.
This adapts the fixed-coefficient part of OpenAICalderon's actual
UniformClassicalResidualCorrection construction (606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause, Copyright 2026 Catalin I. Carstea and Lauri Oksanen) to the
manuscript domain using attributed PDEAtlas global boundary regularity and
the actual project Lax-Milgram/Sobolev/Morrey inverse. Codex AI.
This still does not assert the individual classical DN symbol expansion. -/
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

theorem exists_uniform_parametric_classical_boundary_residual_on_domain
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
    letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (f : P × Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
        (K : Set (Space (m+1))) (hK : IsCompact K)
        (hSupp : ∀ t x,x∉K → f (t,x)=0),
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
        (∀ k, ContDiffOn ℝ ∞
          (fun z : Space (m+1) × P => iteratedFDeriv ℝ k (v z.2) z.1)
          (closure (D.carrier : Set (Space (m+1))) ×ˢ (univ : Set P))) ∧
        ∀ (k N : ℕ) (t : P) (M : ℝ), 0 ≤ M →
          (∀ j≤N, ∀ l≤k+(m+1)+1, ∀ x∈(D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ l (fun z => f (s,z)) x) t‖ ≤ M) →
          ∀ j≤N, ∀ x∈closure (D.carrier : Set (Space (m+1))),
            ‖iteratedFDeriv ℝ j
              (fun s : P => iteratedFDeriv ℝ k (v s) x) t‖ ≤ C k*M := by
  letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
  choose C hC hBound using (fun k =>
    matrixDirichletSource_boundary_all_mixed_jets_on_domain (P := P)
      D A hA a ha hArep hElliptic k)
  refine ⟨C,hC,?_⟩
  intro f hf K hK hSupp
  obtain ⟨v,hv,hrep,hzero,hPDE,_hwords⟩ :=
    exists_matrixDirichletSource_parametric_classical_boundary_residual
      D A hA a ha hArep hElliptic O hO hClosureO f hf K hK hSupp
  refine ⟨v,hv,hrep,hzero,hPDE,?_,?_⟩
  · exact matrixDirichletSource_parametric_standard_jet_joint_smooth
      D A hA a ha hArep hElliptic f hf K hK hSupp v
        (fun t => (hv t).1) hrep
  · intro k N t M hM hResidual
    exact hBound k f hf K hK hSupp v (fun t => (hv t).1) hrep t N M hM hResidual

end WeightedCalderon.DistributionRegularity
