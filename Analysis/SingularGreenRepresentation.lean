module

public import SingularColumnFunctional
public import SingularPointTestInverse
public import ShrinkingDJTests

/-! Full compact smooth source representation and both literal point-source
laws for the actual global constrained singular inverse on an actual open
regular region. The constructed positive point/column functionals, genuine
shrinking quadratic forcing family and actual constrained inverse action
eliminate the point residual. No desired Green law, inverse-action,
shrinking-family or common lower gradient-band certificate is an input.
The fixed background continuity and smoothness on the regular region stay
explicit; deriving them for an arbitrary nonlinear weak solution remains
separate. Dimension two and the full singular range 1<p<2 are retained.
New proof: Codex AI; actual compact-flux/inverse tests
by Codex AI and attributed Mathlib/PDEAtlas/OpenAI Calderon
proofs are reused through the recorded imports. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "point" => actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "column" => actualSingularGreenColumnIntegral D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "γregular" => smoothPositiveWeight_contDiffOn_regular D γ hγ R (hRreg.trans inter_subset_left)
local notation "noncritical" => (fun x hx => (hRreg hx).2)
local notation "forcing" => uniformTestForcing R hR p γ a γregular haR noncritical

 theorem actualSingularGreenColumn_represents_smoothTest (q : Space (m+1)) (hq : q ∈ R)
    (ψ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) : column q hq ψ = point q hq ψ := by
  obtain ⟨β,hβ,hβc,hβR,hβrange,hβone,hβsmall,hβzero⟩ :=
    exists_euclidean_pole_cutoffs R hR q hq
  let η : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1))) := ⟨β 0,hβ 0,hβc 0,hβR 0⟩
  have hηq : η q = 1 := by
    have h : {y : Space (m+1) | β 0 y = 1} ∈ 𝓝 q := hβone 0
    exact (mem_of_mem_nhds h : q ∈ {y : Space (m+1) | β 0 y = 1})
  let b := point q hq η - column q hq η
  have hr (f : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
      point q hq f - column q hq f = f q * b :=
    actualSingularSourcePointValue_residual_eq_mul_value D hp hp2 γ a hγ haCont R hR hRreg haR q hq η hηq f
  obtain ⟨φ,κ,B,K,hκeq,hκ,hB,hK,hKR,hφ,hzero⟩ :=
    exists_shrinking_uniform_DJ_tests (n := m+1) R hR p hp γ a γregular haR noncritical q hq
      (hγ.2 q (subset_closure (hRreg hq).1))
  have hv (k : ℕ) : point q hq (forcing (φ k)) = 0 :=
    (actualSingularSourcePointValue_test_inverse D hp hp2 γ a hγ haCont R hR hRreg haR q hq (φ k)).trans (hφ k).1
  have he (k : ℕ) : column q hq (forcing (φ k)) = -(κ*b) := by
    have h := hr (forcing (φ k))
    rw [hv,(hφ k).2.1] at h
    linarith
  have hT := actualSingularGreenColumnIntegral_tendsto_zero D hp hp2 γ a hγ haCont R hR hRreg haR q hq
    K hK hKR (fun k => forcing (φ k)) (fun k => (hφ k).2.2.1) B (fun k => (hφ k).2.2.2) hzero
  have hb : b = 0 := by
    have hc : Tendsto (fun k => column q hq (forcing (φ k))) atTop (𝓝 (-(κ*b))) :=
      tendsto_const_nhds.congr (fun k => (he k).symm)
    have hz : κ*b = 0 := neg_eq_zero.mp (tendsto_nhds_unique hc hT)
    exact (mul_eq_zero.mp hz).resolve_left hκ.ne'
  have h := hr ψ
  rw [hb,mul_zero] at h
  exact (sub_eq_zero.mp h).symm

 theorem actualSingularGreenKernel_smooth_source_representation (q : Space (m+1)) (hq : q ∈ R)
    (ψ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    Integrable (fun y => Kern (q,y) * ψ y) (domainMeasure D.carrier) ∧
      (∫ y, Kern (q,y) * ψ y ∂domainMeasure D.carrier) = point q hq ψ := by
  exact ⟨column_integrable_mul_compact_test D.carrier ⟨R,hR⟩ (hRreg.trans inter_subset_left) (fun y => Kern (q,y))
    (actualSingularGreenKernel_integrable_on_compact D hp hp2 γ a hγ haCont R hR hRreg haR q hq) ψ,
    actualSingularGreenColumn_represents_smoothTest D hp hp2 γ a hγ haCont R hR hRreg haR q hq ψ⟩

 theorem actualSingularGreenKernel_point_source_rows (q : Space (m+1)) (hq : q ∈ R)
    (φ : TestFunctionOn (m+1) R) :
    Integrable (fun y => Kern (q,y) * (-∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) y)) (domainMeasure D.carrier) ∧
      (∫ y, Kern (q,y) * (-∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) y) ∂domainMeasure D.carrier) = φ.1.toFun q := by
  have h := actualSingularGreenKernel_smooth_source_representation D hp hp2 γ a hγ haCont R hR hRreg haR q hq (forcing φ)
  rw [actualSingularSourcePointValue_test_inverse D hp hp2 γ a hγ haCont R hR hRreg haR q hq φ] at h
  have he (y : Space (m+1)) : forcing φ y = -∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) y := by
    simpa only [uniformTestFlux] using uniformTestForcing_apply R hR p γ a γregular haR noncritical φ y
  simpa only [he] using h

 theorem actualSingularGreenKernel_point_source_columns (q : Space (m+1)) (hq : q ∈ R)
    (φ : TestFunctionOn (m+1) R) :
    Integrable (fun x => Kern (x,q) * (-∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x)) (domainMeasure D.carrier) ∧
      (∫ x, Kern (x,q) * (-∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x) ∂domainMeasure D.carrier) = φ.1.toFun q := by
  have h := actualSingularGreenKernel_point_source_rows D hp hp2 γ a hγ haCont R hR hRreg haR q hq φ
  have he (x : Space (m+1)) : Kern (x,q) = Kern (q,x) :=
    actualSingularGreenKernel_symmetric D hp hp2 γ a hγ haCont R hR hRreg haR x q
  simpa only [he] using h

end WeightedCalderon.SingularSource
end
