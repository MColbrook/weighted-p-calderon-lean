module
public import LocalNativeTestMultiplier
import Mathlib.Tactic

/-! A genuinely point-supported native functional with vanishing shrinking
cutoff tests of every zero-value test is an actual scalar point mass.
This elementary linear/limit reduction displays the cutoff/bound hypotheses;
the Green application must construct them. No point-mass or column-law
certificate is assumed. Codex AI; native LF products and
Mathlib Apache-2.0 limit uniqueness reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_point_supported_eq_point_mass_of_shrinking_test_bound
    (Ω : Opens E) (q : E) (T : 𝓓'(Ω,ℝ))
    (hSupport : ∀ phi : 𝓓(Ω,ℝ),(phi : E → ℝ) =ᶠ[nhds q] 0 → T phi = 0)
    (chi : ℕ → 𝓓(Ω,ℝ))
    (hChi : ∀ k,(chi k : E → ℝ) =ᶠ[nhds q] fun _ => (1 : ℝ))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (nhds 0))
    (hBound : ∀ phi : 𝓓(Ω,ℝ),phi q = 0 →
      ∃ C : ℝ,∀ k : ℕ,
        ‖T (localNativeTestProduct Ω (chi k) (chi k).contDiff.contDiffOn phi)‖ ≤ C*r k) :
    ∃ c : ℝ,∀ phi : 𝓓(Ω,ℝ),T phi = c*phi q := by
  have hCut (phi : 𝓓(Ω,ℝ)) (k : ℕ) :
      T phi = T (localNativeTestProduct Ω (chi k) (chi k).contDiff.contDiffOn phi) := by
    have hz : ((phi-localNativeTestProduct Ω (chi k)
        (chi k).contDiff.contDiffOn phi : 𝓓(Ω,ℝ)) : E → ℝ) =ᶠ[nhds q] 0 := by
      filter_upwards [hChi k] with x hx
      change phi x-phi x*chi k x = 0
      rw [hx]
      ring
    have he := hSupport _ hz
    simpa only [map_sub,sub_eq_zero] using he
  have hZero (phi : 𝓓(Ω,ℝ)) (hphi : phi q = 0) : T phi = 0 := by
    obtain ⟨C,hC⟩ := hBound phi hphi
    have hControl : ∀ k : ℕ,‖T phi‖ ≤ C*r k := by
      intro k
      rw [hCut phi k]
      exact hC k
    have hLimit : Tendsto (fun _ : ℕ => T phi) atTop (nhds 0) :=
      squeeze_zero_norm' (Filter.Eventually.of_forall hControl)
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hr)
    exact tendsto_nhds_unique tendsto_const_nhds hLimit
  refine ⟨T (chi 0),?_⟩
  intro phi
  let phi0 : 𝓓(Ω,ℝ) := phi-phi q • chi 0
  have hChi0 : chi 0 q = 1 := (hChi 0).self_of_nhds
  have hphi0 : phi0 q = 0 := by
    change phi q-phi q*chi 0 q = 0
    rw [hChi0]
    ring
  have hz := hZero phi0 hphi0
  have he : T phi-phi q*T (chi 0) = 0 := by
    simpa only [phi0,map_sub,map_smul,smul_eq_mul] using hz
  exact (sub_eq_zero.mp he).trans (mul_comm _ _)

end WeightedCalderon.DistributionRegularity
