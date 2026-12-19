module
public import FullHolderNonlinearPFluxDivergence
public import FullHolderCoordinateJetReadings
/-! The actual nonlinear Banach map on full C1alpha coefficients and the
closed zero-frontier full C2alpha scalar subspace. Its smoothness is proved
from the convergent full-Holder algebra power calculus, with no C1 input
certificate. This is only the Banach calculus stage; spatial identification
and linearized invertibility are separate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)
variable (B : Set X)

abbrev HolderNonlinearDirichletInput :=
  FullHolder1 X n r U hU a × fullHolder2ZeroBoundary X n r U hU a B

def holderDirichletJet
    (f0 : FullHolder2 X n r U hU a)
    (z : HolderNonlinearDirichletInput X n r U hU a B) :
    HolderDivergenceJetInput X n a :=
  ((fullHolder1ValueCLM X n r U hU a z.1,
    fullHolder1GradientCLM X n r U hU a z.1),
   (fullHolder2GradientCLM X n r U hU a
      (f0+(fullHolder2ZeroBoundary X n r U hU a B).toSubmodule.subtypeL z.2),
    fullHolder2HessianCLM X n r U hU a
      (f0+(fullHolder2ZeroBoundary X n r U hU a B).toSubmodule.subtypeL z.2)))

theorem holderDirichletJet_contDiff
    (f0 : FullHolder2 X n r U hU a) :
    ContDiff ℝ ⊤ (holderDirichletJet X n r U hU a B f0) := by
  unfold holderDirichletJet
  fun_prop

def holderNonlinearDirichletMap (p : ℝ)
    (f0 : FullHolder2 X n r U hU a)
    (inv0 pow0 pow1 : HolderScalar X a)
    (z : HolderNonlinearDirichletInput X n r U hU a B) : HolderScalar X a :=
  holderPFluxDivergence X n a p
    (fullHolder2GradientCLM X n r U hU a f0) inv0 pow0 pow1
    (holderDirichletJet X n r U hU a B f0 z)

theorem holderNonlinearDirichletMap_contDiffAt (p : ℝ)
    (f0 : FullHolder2 X n r U hU a)
    (inv0 pow0 pow1 : HolderScalar X a)
    (z : HolderNonlinearDirichletInput X n r U hU a B)
    (hz : ‖holderNormalizedSquaredLength X n a
      (fullHolder2GradientCLM X n r U hU a f0) inv0
      (holderDirichletJet X n r U hU a B f0 z).2.1‖ < 1) :
    ContDiffAt ℝ ⊤
      (holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1) z := by
  exact (holderPFluxDivergence_contDiffAt X n a p
    (fullHolder2GradientCLM X n r U hU a f0) inv0 pow0 pow1
      (holderDirichletJet X n r U hU a B f0 z) hz).comp z
        (holderDirichletJet_contDiff X n r U hU a B f0).contDiffAt

theorem holderNonlinearDirichletMap_contDiffAt_background (p : ℝ)
    (f0 : FullHolder2 X n r U hU a)
    (inv0 pow0 pow1 : HolderScalar X a)
    (gamma0 : FullHolder1 X n r U hU a) :
    ContDiffAt ℝ ⊤
      (holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1)
      (gamma0,0) := by
  apply holderNonlinearDirichletMap_contDiffAt
  simp [holderDirichletJet]

end WeightedCalderon.HolderBanach
end
