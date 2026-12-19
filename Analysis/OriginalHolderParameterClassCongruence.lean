module
public import OriginalHolderNonlinearModel
public import FullHolderClosedJetUniqueness
/-! Actual parameter-class uniqueness and original weak equation
congruence. Equality of the scalar values on the ENTIRE closure fixes
the full C1alpha jet; actual derivatives are not independent choices.
The original weak equation depends only on the AE coefficient. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem actual_isWeakSolution_of_weight_ae_eq
    {n : ℕ} (Omega : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (gamma Gamma u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution Omega p Gamma u g)
    (hWeight : gamma=ᵐ[domainMeasure Omega] Gamma) :
    IsWeakSolution Omega p gamma u g := by
  refine ⟨hu.1,hu.2.1,?_⟩
  intro phi h hphi hzero
  have hOld := hu.2.2 phi h hphi hzero
  have hEqual : fluxPairDensity p gamma g h=ᵐ[domainMeasure Omega]
      fluxPairDensity p Gamma g h := by
    filter_upwards [hWeight] with x hx
    exact congrArg (fun c : ℝ => c*‖g x‖^(p-2)*inner ℝ (g x) (h x)) hx
  exact ⟨hOld.1.congr hEqual.symm,(integral_congr_ae hEqual).trans hOld.2⟩

end WeightedCalderon.WeakProblem

namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem originalHolder1_eq_of_closed_scalar_values
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (a : ℝ)
    (f g : OriginalHolder1 D a)
    (hValues : ∀ x : closure (D.carrier : Set (Space (m+1))),
      holderScalarValue _ f.val.1 x=holderScalarValue _ g.val.1 x) : f=g := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨A,hA,hAi⟩ := GreenSource.exists_smooth_physical_boundary_atlas D
  letI := A
  exact fullHolder1_eq_of_closed_scalar_values (originalHolderClosureRetraction D)
    (fun x hx => originalHolderClosureRetraction_coe D hx) a f g hValues

end WeightedCalderon.HolderBanach
end
