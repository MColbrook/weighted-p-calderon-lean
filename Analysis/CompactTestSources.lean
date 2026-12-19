module

public import SupportedL2Source

/-! The literal compact smooth test space maps linearly into the actual
physical L2 source space. All representative and linearity identities are
proved; no evaluation or PDE assertion is included. This supplies genuine
source linearity for the Green point-evaluation residual.
Reuse: Mathlib compact-support Lp membership and Lp representatives.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem smoothTest_memLp_two_domain
    (Ω : TopologicalSpace.Opens (Space n)) (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (φ : SmoothTest Ω) : MemLp (φ : Space n → ℝ) 2 (domainMeasure Ω) := by
  letI : IsFiniteMeasure (domainMeasure Ω) := ⟨by
    change volume.restrict (Ω : Set (Space n)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top⟩
  exact φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

 def compactTestSource
    (Ω : TopologicalSpace.Opens (Space n)) (hΩb : Bornology.IsBounded (Ω : Set (Space n))) :
    SmoothTest Ω →ₗ[ℝ] DerivLp n 2 (Ω : Set (Space n)) where
  toFun φ := (smoothTest_memLp_two_domain Ω hΩb φ).toLp (φ : Space n → ℝ)
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(smoothTest_memLp_two_domain Ω hΩb (φ+ψ)).coeFn_toLp,
      Lp.coeFn_add ((smoothTest_memLp_two_domain Ω hΩb φ).toLp (φ : Space n → ℝ))
        ((smoothTest_memLp_two_domain Ω hΩb ψ).toLp (ψ : Space n → ℝ)),
      (smoothTest_memLp_two_domain Ω hΩb φ).coeFn_toLp,
      (smoothTest_memLp_two_domain Ω hΩb ψ).coeFn_toLp] with x hsum hadd hφ hψ
    calc
      _ = (φ+ψ) x := hsum
      _ = φ x + ψ x := rfl
      _ = _ := (congrArg₂ (· + ·) hφ hψ).symm
      _ = _ := hadd.symm
  map_smul' t φ := by
    apply Lp.ext
    filter_upwards [(smoothTest_memLp_two_domain Ω hΩb (t • φ)).coeFn_toLp,
      Lp.coeFn_smul t ((smoothTest_memLp_two_domain Ω hΩb φ).toLp (φ : Space n → ℝ)),
      (smoothTest_memLp_two_domain Ω hΩb φ).coeFn_toLp] with x hsmul hclass hφ
    calc
      _ = (t • φ) x := hsmul
      _ = t • φ x := rfl
      _ = _ := congrArg (fun z : ℝ => t • z) hφ.symm
      _ = _ := hclass.symm

 theorem compactTestSource_ae
    (Ω : TopologicalSpace.Opens (Space n)) (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (φ : SmoothTest Ω) :
    (compactTestSource Ω hΩb φ : Space n → ℝ) =ᵐ[domainMeasure Ω] φ :=
  (smoothTest_memLp_two_domain Ω hΩb φ).coeFn_toLp

end WeightedCalderon.GreenSource
end
