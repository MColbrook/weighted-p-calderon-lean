module
public import FirstLogUniformGlobalCappedGradientBound
public import FirstLogUniformCappedEnergy
public import CappedOriginalUniformEnergy

/-! True source-only original-weight capped Dirichlet family with a GLOBAL
uniform essential gradient bound. The genuine datum graph, variational
weak states, their actual uniform initial relative energy and the full
infinite global Moser bound are constructed. One positive N and initial energy E precede ALL coefficients b with only\n|b| and ||Db|| bounded ON Ω, and all
original caps. No unknown gradient bound, H2/test/iteration/energy or
regularity certificate is supplied. Every real p>1 and dimension n>=2.
The original-cap limit and closure C1,alpha remain separate obligations.
Reuse attributed actual source/variational/trace/constitutive/Sobolev and
real Moser proofs; new domain-only first-log uniform refactoring Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 250000

 theorem exists_first_log_uniform_global_capped_gradient {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1 < p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J0 J1 : ℝ) (hJ0 : 0 ≤ J0) (hJ1 : 0 ≤ J1) :
    ∃ (H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (E N : ℝ),
      0 ≤ E ∧ 0 < N ∧
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f0 ∧
      (wkpGradientCLM H : Space (m+1) → Space (m+1))
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] gradient f0 ∧
      ∀ b : Space (m+1) → ℝ,ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x ∈ D.carrier,|b x| ≤ J0) →
      (∀ x ∈ D.carrier,‖gradient b x‖ ≤ J1) →
      ∀ ε : ℝ,0 < ε → ε ≤ 1 → ∀ L : ℝ,1 ≤ L →
        ∃ U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
          U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
            (Ω := (D.carrier : Set (Space (m+1)))) ∧
          (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
            Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
              (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
              (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
                ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) ∧
          Integrable (nativeCappedRelativeSize p ε L U)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedRelativeSize p ε L U x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ≤ E ∧
          (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
            ‖wkpGradientCLM U x‖ ≤ N) := by
  obtain ⟨H,E,hE,hbase,hgrad,hFamily⟩ :=
    exists_first_log_uniform_capped_weak_Dirichlet_energy D hn p hp f0 hf0 J0 hJ0
  obtain ⟨C,hC,hBound⟩ := exists_first_log_uniform_global_capped_gradient_bound D p hp f0 hf0 J1 hJ1
  let N := C*((SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ+1+E)^((2*cappedIterationBaseExponent p)⁻¹)
  have hN : 0 < N := by
    have hvol : 0 ≤ (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ := ENNReal.toReal_nonneg
    have hi : 0 < (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ+1+E := by linarith
    dsimp only [N]
    exact mul_pos hC (Real.rpow_pos_of_pos hi _)
  refine ⟨H,E,N,hE,hN,hbase,hgrad,?_⟩
  intro b hb hbc hval hDb ε hε hε1 L hL
  obtain ⟨U,htrace,hweak,hi,henergy⟩ := hFamily b hb hval ε hε hε1 L hL
  exact ⟨U,htrace,hweak,hi,henergy,hBound E hE b hb hbc hDb ε hε hε1 L hL U H hbase htrace hweak henergy⟩

end WeightedCalderon.Extension
