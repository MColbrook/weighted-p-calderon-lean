module

public import SuperquadraticColumnFunctional
public import SuperquadraticGreenPointSource
public import BoundarySourceTestInverse
public import BoundaryJoinedTestForcing
public import ShrinkingDJTests

/-! The ACTUAL p>2 weighted inverse Green kernel represents every compact
smooth regular-set source even at poles inside its support. True inverse
and kernel positivity give a proved scalar point residual; one genuine
compact negative-identity-jet test has forcing trace(DJ(q))>0. The proved
source inverse action and actual Green pole law kill that scalar. No
point-representation, inverse-action or pole-L2 certificate is supplied.
New assembly Codex AI; actual source inverse action
and negative-identity tests by Codex AI, retaining attribution.
Includes dimension two and multiple regular components. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha Rstar

local notation "globalGreen" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "Ropen" => (⟨Rstar,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
local notation "reading" => actualCompactBoundaryReading D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "smooth" => actualCompactBoundaryReading_smooth D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "reciprocity" => actualCompactBoundaryReading_integral_reciprocity D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

local notation "point" => actualSuperquadraticSourcePointValue
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "column" => actualSuperquadraticGreenColumnIntegral
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "noncritical" => (fun x hx => (boundaryJoinedRegular_subset_regular D.carrier a Γ hx).2)

 theorem actualSuperquadraticSourcePointValue_eq_column
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : SmoothTest Ropen) :
    point q hq φ = column q hq φ := by
  obtain ⟨χ,hχ,hχc,hχR,hχrange,hχone,hχsmall,hχzero⟩ :=
    exists_euclidean_pole_cutoffs Rstar hR q hq
  let η : SmoothTest Ropen := ⟨χ 0,hχ 0,hχc 0,hχR 0⟩
  have hηq : η q = 1 := (hχone 0).self_of_nhds
  have hγq : 0 < γ q := lt_of_lt_of_le hc (hγlo q (hRΩ hq))
  have htests := exists_shrinking_uniform_DJ_tests (n := m+1) Rstar hR p
    (lt_trans one_lt_two hp) γ a hγR haR noncritical q hq hγq
  rcases htests with ⟨tests,κ,B,K,hκeq,hκ,hB,hK,hKR,hjets,haway⟩
  let ψ : SmoothTest Ropen :=
    ⟨(tests 0).1.toFun,(tests 0).1.contDiff,(tests 0).1.hasCompactSupport,(tests 0).2⟩
  have hnative : sourceSmoothTestOn Ropen ψ = tests 0 := rfl
  let f : SmoothTest Ropen :=
    boundaryJoinedTestForcing p D γ a haCont Γ hγR haR ψ
  have hfq : f q = κ := by
    change uniformTestForcing Rstar hR p γ a hγR haR noncritical
      (sourceSmoothTestOn Ropen ψ) q = κ
    rw [hnative]
    exact (hjets 0).2.1
  have hpoint : point q hq f = ψ q := by
    change reading f q = ψ q
    exact (actualCompactBoundaryReading_test_inverse D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR ψ) hq
  have hforcing (x : Space (m+1)) : f x =
      -(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun y => fluxDerivative p (γ y) (a y) (gradient (ψ : Space (m+1) → ℝ) y) i) x) := by
    exact boundaryJoinedTestForcing_apply p D γ a haCont Γ hγR haR ψ x
  have hcolumn : column q hq f = ψ q := by
    change (∫ x, globalGreen (q,x) * f x ∂domainMeasure D.carrier) = ψ q
    calc
      _ = ∫ x, globalGreen (q,x) *
          (-(∑ i : Fin (m+1), PDE.partialDeriv i
            (fun y => fluxDerivative p (γ y) (a y)
              (gradient (ψ : Space (m+1) → ℝ) y) i) x)) ∂domainMeasure D.carrier := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hforcing x]
      _ = ψ q := (actualSuperquadraticGreenKernel_point_source_rows
        D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        q hq (sourceSmoothTestOn Ropen ψ)).2
  have hres := actualSuperquadraticSourcePointValue_residual_eq_mul_value
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    q hq η hηq f
  rw [hpoint,hcolumn,sub_self,hfq] at hres
  have hz : point q hq η - column q hq η = 0 :=
    (mul_eq_zero.mp hres.symm).resolve_left hκ.ne'
  have he := actualSuperquadraticSourcePointValue_residual_eq_mul_value
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    q hq η hηq φ
  rw [hz,mul_zero] at he
  exact sub_eq_zero.mp he

 theorem actualSuperquadraticGreenKernel_represents_compact_smooth_source
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : SmoothTest Ropen) :
    Integrable (fun y => globalGreen (q,y) * φ y) (domainMeasure D.carrier) ∧
      (∫ y, globalGreen (q,y) * φ y ∂domainMeasure D.carrier) = reading φ q := by
  refine ⟨column_integrable_mul_compact_test D.carrier Ropen hRΩ
    (fun y => globalGreen (q,y))
    (actualSuperquadraticGreenKernel_integrable_on_compact D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq) φ,?_⟩
  exact (actualSuperquadraticSourcePointValue_eq_column D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq φ).symm

 theorem actualSuperquadraticGreenKernel_represents_compact_smooth_source_at_index
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K)
    (q : Space (m+1)) (hq : q ∈ Rstar) :
    Integrable (fun y => globalGreen (q,y) * φ y) (domainMeasure D.carrier) ∧
      (∫ y, globalGreen (q,y) * φ y ∂domainMeasure D.carrier) =
        actualBoundarySmoothReading D c C N hp hc hC hN γ a
          hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
          K hK hKR φ hφK q := by
  have h := actualSuperquadraticGreenKernel_represents_compact_smooth_source
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    q hq φ
  exact ⟨h.1,h.2.trans ((actualCompactBoundaryReading_eq_on_support_window
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    φ K hK hKR hφK) hq)⟩

end WeightedCalderon.SuperquadraticSource
end
