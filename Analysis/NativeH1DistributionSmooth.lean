module

public import NativeMatrixHarmonicSmoothGlobal
public import NativeMatrixTestPairing
public import MatrixSourceClassical

/-! Literal native distribution represented by an actual homogeneous H1 graph
has a constructed smooth classical reading of the SAME distribution.
AI-author Codex AI; actual PDEAtlas regularity and Mathlib
distribution AE congruence are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeH1_harmonic_distribution_smooth
    (O : Opens E) (hn : 0 < n)
    (A : Fin n → Fin n → DerivLp n ∞ (O : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (O : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (O : Set E)] a i j)
    (u : WkpSpaceOn n 1 2 (O : Set E))
    (hu : IsInteriorWeakDivergenceSolution A 0 u) (T : 𝓓'(O,ℝ))
    (hrep : T = Distribution.ofFun O (wkpBaseCoordinateCLM u : E → ℝ)
      (volume.restrict (O : Set E)) ⊤) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (O : Set E) ∧
      (∀ x ∈ (O : Set E), CalderonN.Elliptic.Lop a f x = 0) ∧
      T = Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ := by
  obtain ⟨f,hf,hfrep⟩ :=
    nativeH1_harmonic_exists_smooth O hn A hA a ha hArep u hu
  have hzero : ((0 : DerivLp n 2 (O : Set E)) : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (O : Set E)] (fun _ => (0 : ℝ)) :=
    Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n (O : Set E))
  have hpde : ∀ x ∈ (O : Set E), -CalderonN.Elliptic.Lop a f x = 0 := by
    apply matrix_weak_representative_classical_source (O : Set E) O.isOpen A a
      ha hArep (0 : DerivLp n 2 (O : Set E)) u hu f (fun _ => (0 : ℝ))
      hf hfrep continuousOn_const hzero
  refine ⟨f,hf,?_,?_⟩
  · intro x hx
    simpa only [Pi.zero_apply,neg_eq_zero] using hpde x hx
  · have hf' : f =ᵐ[volume.restrict (O : Set E)]
        (wkpBaseCoordinateCLM u : E → ℝ) := hfrep
    have href : (wkpBaseCoordinateCLM u : E → ℝ)
        =ᵐ[(volume.restrict (O : Set E)).restrict (O : Set E)] f :=
      ae_restrict_of_ae hf'.symm
    exact hrep.trans (Distribution.ofFun_congr_ae
      (Ω := O) (μ := volume.restrict (O : Set E)) (n := ⊤) href)

end WeightedCalderon.DistributionRegularity
end
