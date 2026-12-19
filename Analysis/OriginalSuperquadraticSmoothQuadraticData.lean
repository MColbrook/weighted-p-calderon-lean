module
public import OriginalBoundaryQuadraticValue
public import ActualSuperquadraticSmoothDataBridge
public import ActualSuperquadraticQDataBridge
public import OriginalCompactSmoothPhysicalTrace

/-! ONLY the paper's actual smooth quadratic VALUES at one fixed original
datum determine the WHOLE superquadratic DATA. No nonlinear DN responses
on neighbouring data are assumed. The canonical value is proved equal to
the literal original affine minimum by OriginalBoundaryQuadraticValue.
Codex AI; actual smooth trace density, original weighted completion,
Hilbert minimum and original two-sided reduced-energy variation reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open Set Filter MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal Topology ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem actualSuperquadraticDataForm_eq_of_smooth_quadratic_values
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 2 < p)
    {γ1 γ2 u1 u2 : X → ℝ} {a1 a2 : X → X}
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hu1 : IsWeakSolution D.carrier p γ1 u1 a1)
    (hu2 : IsWeakSolution D.carrier p γ2 u2 a2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set X)))
    (F : BoundaryData D p)
    (hTrace1 : geometricTrace D hu1.2.1 = boundaryValue D F)
    (hTrace2 : geometricTrace D hu2.2.1 = boundaryValue D F)
    (hQ : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens X),ℝ),
      nonlinearBoundaryQuadraticValue D hn hu1.1 γ1 hγ1 F
        (originalSmoothBoundaryDatum D hu1.1 φ.toFun φ.contDiff) =
      nonlinearBoundaryQuadraticValue D hn hu2.1 γ2 hγ2 F
        (originalSmoothBoundaryDatum D hu1.1 φ.toFun φ.contDiff)) :
    actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1 =
      actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2 := by
  apply actualSuperquadraticDataForm_eq_of_smooth_weighted_minima D hp
    γ1 γ2 a1 a2 hγ1 hγ2 ha1 ha2
  dsimp only
  intro φ
  let H := originalSmoothBoundaryDatum D hu1.1 φ.toFun φ.contDiff
  have hQeq :=
    (nonlinearBoundaryQuadraticValue_eq_superquadraticBoundaryQ
      D hn hp hγ1 hu1 F H hTrace1).symm.trans
      ((hQ φ).trans (nonlinearBoundaryQuadraticValue_eq_superquadraticBoundaryQ
        D hn hp hγ2 hu2 F H hTrace2))
  have hSelf1 := actualSuperquadraticDataForm_self_higher D hp hγ1 hu1 ha1 H
  have hSelf2 := actualSuperquadraticDataForm_self_higher D hp hγ2 hu2 ha2 H
  dsimp only [H] at hSelf1 hSelf2
  rw [physicalHigherBoundaryEmbedding_originalSmoothBoundaryDatum_compact D hp φ]
    at hSelf1 hSelf2
  have hMin1 := actualSuperquadraticDataForm_self_compact_smooth_minimum
    D hp γ1 a1 hγ1 ha1 φ
  have hMin2 := actualSuperquadraticDataForm_self_compact_smooth_minimum
    D hp γ2 a2 hγ2 ha2 φ
  exact hMin1.symm.trans (hSelf1.trans (hQeq.trans (hSelf2.symm.trans hMin2)))

end WeightedCalderon.SuperquadraticSource
