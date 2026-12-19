module
public import FullHolderCoordinateJetReadings
public import ActualBanachC1ParameterIFTOpenDomain
/-! Minimal actual C1 IFT application on the full Holder spaces.
F is an OPAQUE FUNCTION VARIABLE. All concrete inherited Banach
instances are fixed here before any nonlinear-map/native-domain
substitution. The final original theorem proves every premise.
No solver or inverse is assumed in the final source theorem. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (X : Type u) [MetricSpace X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) (B : Set X)

theorem fullHolder_actual_C1_IFT_opaque_function
    (F : (FullHolder1 X n r U hU a×fullHolder2ZeroBoundary X n r U hU a B) →
      HolderScalar X a)
    (coefficient : FullHolder1 X n r U hU a)
    (hF0 : ContDiffAt ℝ 1 F (coefficient,0))
    (hZero : F (coefficient,0)=0)
    (hInv0 : (actualSecondVariableDerivative F (coefficient,0)).IsInvertible)
    (O : Set (FullHolder1 X n r U hU a×fullHolder2ZeroBoundary X n r U hU a B))
    (hOpen : IsOpen O) (hBase : (coefficient,0)∈O) :
    ∃ (S : FullHolder1 X n r U hU a → fullHolder2ZeroBoundary X n r U hU a B)
      (W : Set (FullHolder1 X n r U hU a)),
      IsOpen W ∧ coefficient∈W ∧ S coefficient=0 ∧ ContDiffOn ℝ 1 S W ∧
      ∀ c∈W,(c,S c)∈O ∧ F (c,S c)=0 := by
  exact actual_C1_parameter_IFT_with_open_graph_domain
    (P := ↥(FullHolder1 X n r U hU a))
    (V := ↥(fullHolder2ZeroBoundary X n r U hU a B))
    (Y := ↥(HolderScalar X a))
    F coefficient hF0 hZero hInv0 O hOpen hBase

end WeightedCalderon.HolderBanach
end
