module
public import FullHolderNonlinearDirichletMap
/-! The actual nonlinear spatial-jet map is C1 on its genuinely OPEN
normalized noncritical domain, and that domain contains the background.
No open-set or differentiability certificate is input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) (B : Set X)

def holderDirichletRegularDomain
    (f0 : FullHolder2 X n r U hU a) (inv0 : HolderScalar X a) :
    Set (HolderNonlinearDirichletInput X n r U hU a B) :=
  {z | ‖holderNormalizedSquaredLength X n a f0.val.2.1 inv0
    (holderDirichletJet X n r U hU a B f0 z).2.1‖<1}

theorem holderDirichletRegularDomain_isOpen
    (f0 : FullHolder2 X n r U hU a) (inv0 : HolderScalar X a) :
    IsOpen (holderDirichletRegularDomain X n r U hU a B f0 inv0) := by
  have hGrad : Continuous (fun z : HolderNonlinearDirichletInput X n r U hU a B =>
      (holderDirichletJet X n r U hU a B f0 z).2.1) :=
    (holderDirichletJet_contDiff X n r U hU a B f0).continuous.snd.fst
  exact isOpen_lt
    (((holderNormalizedSquaredLength_contDiff X n a f0.val.2.1 inv0).continuous.comp
      hGrad).norm) continuous_const

theorem holderDirichletRegularDomain_background
    (f0 : FullHolder2 X n r U hU a) (inv0 : HolderScalar X a)
    (coefficient : FullHolder1 X n r U hU a) :
    (coefficient,0)∈holderDirichletRegularDomain X n r U hU a B f0 inv0 := by
  have hGrad : (holderDirichletJet X n r U hU a B f0 (coefficient,0)).2.1=
      f0.val.2.1 := by
    simp only [holderDirichletJet,map_zero,add_zero]
    rfl
  change ‖holderNormalizedSquaredLength X n a f0.val.2.1 inv0
    (holderDirichletJet X n r U hU a B f0 (coefficient,0)).2.1‖<1
  rw [hGrad,holderNormalizedSquaredLength_self,norm_zero]
  exact zero_lt_one

theorem holderNonlinearDirichletMap_contDiffOn_regularDomain
    (p : ℝ) (f0 : FullHolder2 X n r U hU a)
    (inv0 pow0 pow1 : HolderScalar X a) :
    ContDiffOn ℝ 1
      (holderNonlinearDirichletMap X n r U hU a B p f0 inv0 pow0 pow1)
      (holderDirichletRegularDomain X n r U hU a B f0 inv0) := by
  intro z hz
  exact ((holderNonlinearDirichletMap_contDiffAt
    X n r U hU a B p f0 inv0 pow0 pow1 z hz).of_le (by simp)).contDiffWithinAt

end WeightedCalderon.HolderBanach
end
