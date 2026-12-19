module
public import ClosedPointwiseMultiplier
public import SmoothTestRestriction
/-! Two genuine continuous Lp readouts with a common dominating local measure
agree on the entire normed carrier once they agree on an actual dense test
family. Both possibly different exponents are retained. Codex AI
Codex AI; the attributed actual AE subsequence theorem reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PointwiseClosed
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_Lp_readouts_eq_of_dense_tests
    {X H E T : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : ℝ≥0∞} [Fact (1≤P)] [Fact (1≤Q)]
    (μ₁ μ₂ ν : Measure X) (hν₁ : ν≤μ₁) (hν₂ : ν≤μ₂)
    (S : T→H) (hS : DenseRange S)
    (R₁ : H→L[ℝ] Lp E P μ₁) (R₂ : H→L[ℝ] Lp E Q μ₂)
    (hTests : ∀ t:T,(R₁ (S t) : X→E)=ᵐ[ν](R₂ (S t) : X→E)) :
    ∀ u:H,(R₁ u : X→E)=ᵐ[ν](R₂ u : X→E) := by
  intro u
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (hS u)
  choose t ht using hv
  have hseq : Tendsto (fun j=>S (t j)) atTop (𝓝 u) := by simpa only [ht] using hlim
  let A := (Lp.restrictionCLMOfLE hν₁).comp R₁
  let B := (Lp.restrictionCLMOfLE hν₂).comp R₂
  have hLocal (j:ℕ) : (fun x=>(ContinuousLinearMap.id ℝ E) (A (S (t j)) x))
      =ᵐ[ν](B (S (t j)) : X→E) := by
    filter_upwards [Lp.restrictionCLMOfLE_apply_ae hν₁ (R₁ (S (t j))),
      Lp.restrictionCLMOfLE_apply_ae hν₂ (R₂ (S (t j))),hTests (t j)] with x h₁ h₂ htj
    exact h₁.trans (htj.trans h₂.symm)
  have he := ae_multiplier_of_tendsto_Lp (fun _=>ContinuousLinearMap.id ℝ E)
    (fun j=>A (S (t j))) (fun j=>B (S (t j))) (A u) (B u)
    ((A.continuous.tendsto u).comp hseq) ((B.continuous.tendsto u).comp hseq) hLocal
  filter_upwards [he,Lp.restrictionCLMOfLE_apply_ae hν₁ (R₁ u),
    Lp.restrictionCLMOfLE_apply_ae hν₂ (R₂ u)] with x hx h₁ h₂
  exact h₁.symm.trans (hx.trans h₂)

end WeightedCalderon.PointwiseClosed
end
