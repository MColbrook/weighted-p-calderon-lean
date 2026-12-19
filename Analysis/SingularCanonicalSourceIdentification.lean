module
public import SingularSmoothPositivity
public import SingularH10Source

/-! True equality of the raw-source selected singular inverse and the
numerical completion-adjoint inverse, derived from actual constrained
H10 source uniqueness. It transports genuine all-L2 source pairings to
the SAME canonical physical inverse without changing the critical-set or
finite-energy admissibility class. No inverse-identification certificate
is supplied. New assembly by Codex AI, reusing
Palomar AI's attributed actual singular reconstruction/uniqueness proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Set Filter SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
  (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
  (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)

local notation "hγnonneg" => hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
local notation "M" => SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
local notation "H10" => H¹₀((D.carrier : Set (Space (m + 1))))
local notation "I" => h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "LoadSpace" => Lp ℝ 2 (domainMeasure D.carrier)

 theorem actualSingularSource_eq_h10Representative_source
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (F : Lp ℝ 2 (domainMeasure D.carrier)) :
    actualSingularSource D hp hp2 γ a hγ ha F=
      I (sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound F) := by
  exact (exists_unique_H10_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound F).unique
    (actualSingularSource_isSolution D hp hp2 γ a hγ ha F)
    (h10SourceSolution D hp hp2 c N hc hN γ a hγm ham hγlo haBound F)

 theorem actualSingularSource_eq_completion_operator
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    actualSingularSource D hp hp2 γ a hγ ha=
      (I).comp (sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound) := by
  apply ContinuousLinearMap.ext
  intro F
  exact actualSingularSource_eq_h10Representative_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound hγ ha F

 theorem singular_source_pairing_actual_physical
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (F H : Lp ℝ 2 (domainMeasure D.carrier)) :
    Integrable (fun x => F x*baseCoordCLM (actualSingularSource D hp hp2 γ a hγ ha H) x)
      (domainMeasure D.carrier) ∧
      ⟪sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound F,
        sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound H⟫_ℝ=
      ∫ x,F x*baseCoordCLM (actualSingularSource D hp hp2 γ a hγ ha H) x ∂domainMeasure D.carrier := by
  rw [actualSingularSource_eq_h10Representative_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound hγ ha H]
  exact ⟨source_product_integrable D hp hp2 c N hc hN γ a hγm ham hγlo haBound F
    (sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound H),
    source_equation D hp hp2 c N hc hN γ a hγm ham hγlo haBound F
      (sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound H)⟩

end WeightedCalderon.SingularSource
