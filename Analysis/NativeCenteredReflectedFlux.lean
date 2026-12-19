module
public import NativeReflectedConstantFlux
public import PDE.Elliptic.Regularity.Interior.Schauder.Comparison
import Mathlib.Tactic

/-! Genuine bounded-domain centering of the parity-reflected forcing.
The baseline is constructed in L2 on the finite domain and proved divergence-free
against every actual H10 test. Thus no constant on the infinite halfspace is
claimed to lie in L2, and no reflected forcing continuity is assumed.
Reuses PDEAtlas interior forms/true Sobolev spaces and Mathlib Hilbert calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

def nativeCenteredReflectedFlux {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1))))
    [IsFiniteMeasure (domainMeasure (m+1) O)]
    (F : Fin (m+1) → DerivLp (m+1) 2 O)
    (c : Fin (m+1) → ℝ) (i : Fin (m+1)) : DerivLp (m+1) 2 O :=
  F i - nativeReflectedConstantFlux O c i

theorem nativeCenteredReflectedFlux_ae {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1))))
    [IsFiniteMeasure (domainMeasure (m+1) O)]
    (F : Fin (m+1) → DerivLp (m+1) 2 O)
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hF : ∀ i, (F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) O] f i)
    (c : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    (nativeCenteredReflectedFlux O F c i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) O] fun x => f i x - nativeParityConstantField c i x := by
  filter_upwards [Lp.coeFn_sub (F i) (nativeReflectedConstantFlux O c i),
    hF i,nativeReflectedConstantFlux_ae O c i] with x hs hf hc
  change (F i - nativeReflectedConstantFlux O c i) x = _
  rw [hs,Pi.sub_apply,hf,hc]

theorem nativeCenteredReflectedFlux_pairing {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : MeasurableSet O)
    [IsFiniteMeasure (domainMeasure (m+1) O)]
    (F : Fin (m+1) → DerivLp (m+1) 2 O)
    (c : Fin (m+1) → ℝ) (V : H10SpaceOn (m+1) O) :
    (∑ i, ⟪nativeCenteredReflectedFlux O F c i,derivCoordCLM i V⟫_ℝ) =
      ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [nativeCenteredReflectedFlux,inner_sub_left,
    nativeReflectedConstantFlux_pair_zero O hO c i V,sub_zero]

theorem native_divergence_equation_center_reflected_flux {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : MeasurableSet O)
    [IsFiniteMeasure (domainMeasure (m+1) O)]
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ O)
    (u : H1SpaceOn (m+1) O)
    (F : Fin (m+1) → DerivLp (m+1) 2 O) (c : Fin (m+1) → ℝ)
    (hu : ∀ V : H10SpaceOn (m+1) O,
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) u V =
        ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∀ V : H10SpaceOn (m+1) O,
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) u V =
        ∑ i, ⟪nativeCenteredReflectedFlux O F c i,derivCoordCLM i V⟫_ℝ := by
  intro V
  rw [nativeCenteredReflectedFlux_pairing O hO F c V]
  exact hu V

end WeightedCalderon.CriticalRegularity
