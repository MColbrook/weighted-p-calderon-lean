module
public import NativePointMassFromShrinkingTests
import Mathlib.Tactic

/-! A native point-supported distribution is zero when every true cutoff test
action tends to zero. The cutoff germs and numerical bound remain explicit;
the application constructs them. No order or point-mass certificate.
Codex AI, adapting the attributed elementary shrinking proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_point_supported_zero_of_shrinking_test_bound
    (Ω : Opens E) (q : E) (T : 𝓓'(Ω,ℝ))
    (hSupport : ∀ phi : 𝓓(Ω,ℝ),(phi : E → ℝ)=ᶠ[nhds q] 0 → T phi=0)
    (chi : ℕ → 𝓓(Ω,ℝ))
    (hChi : ∀ k,(chi k : E → ℝ)=ᶠ[nhds q] fun _ => (1 : ℝ))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (nhds 0))
    (hBound : ∀ phi : 𝓓(Ω,ℝ),∃ C : ℝ,∀ k : ℕ,
      ‖T (localNativeTestProduct Ω (chi k) (chi k).contDiff.contDiffOn phi)‖
        ≤ C*r k) : T=0 := by
  ext phi
  have hCut (k : ℕ) :
      T phi=T (localNativeTestProduct Ω (chi k) (chi k).contDiff.contDiffOn phi) := by
    have hz : ((phi-localNativeTestProduct Ω (chi k)
        (chi k).contDiff.contDiffOn phi : 𝓓(Ω,ℝ)) : E → ℝ)=ᶠ[nhds q] 0 := by
      filter_upwards [hChi k] with x hx
      change phi x-phi x*chi k x=0
      rw [hx]
      ring
    simpa only [map_sub,sub_eq_zero] using hSupport _ hz
  obtain ⟨C,hC⟩ := hBound phi
  have hControl : ∀ k : ℕ,‖T phi‖≤C*r k := by
    intro k
    rw [hCut k]
    exact hC k
  have hLimit : Tendsto (fun _ : ℕ => T phi) atTop (nhds 0) :=
    squeeze_zero_norm' (Filter.Eventually.of_forall hControl)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hr)
  exact tendsto_nhds_unique tendsto_const_nhds hLimit

end WeightedCalderon.DistributionRegularity
