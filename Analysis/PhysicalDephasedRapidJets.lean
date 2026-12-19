module
public import PhysicalPlaneDephase
public import Proof.CalderonN.BilinearFamilyJetBounds

/-! Multiplying the ACTUAL conormal Poisson error by the true inverse plane
phase preserves arbitrary rapid decay after the exact frequency-derivative
loss. This is the product estimate used in the genuine physical DN expansion.
The bilinear jet proof and dephase argument reuse attributed OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause (Carstea/Oksanen).
New composition: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n : ℕ}

theorem physical_dephased_rapid_jet_bound
    {U J : Set (X n × X n)} (hU : IsOpen U)
    (hJ : IsCompact J) (hJU : J⊆U) (R N : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ (h C : ℝ),0<h → h≤1 → 0≤C →
      ∀ (e : X n × X n → ℂ),ContDiffOn ℝ ∞ e U →
        (∀ q∈J,∀ j≤N,‖iteratedFDeriv ℝ j e q‖≤C*h^(R+N)) →
      ∀ q∈J,∀ j≤N,
        ‖iteratedFDeriv ℝ j (fun q => h • (physicalPlaneDephase h q*e q)) q‖≤B*C*h^R := by
  obtain ⟨B,hB,hOsc⟩ := uniform_physicalPlaneDephase_jets hJ N
  let L := ContinuousLinearMap.mul ℝ ℂ
  refine ⟨‖L‖*2^N*B,by positivity,?_⟩
  intro h C hh hh1 hC e he hE q hq j hj
  have heAt := he.contDiffAt (hU.mem_nhds (hJU hq))
  have hMul := ShrinkingSpheres.norm_iteratedFDeriv_bilinear_common_bound L
    (physicalPlaneDephase h) e q (physicalPlaneDephase_contDiff h).contDiffAt
      heAt N (B*h⁻¹^N) (C*h^(R+N)) (by positivity) (by positivity)
        (hOsc q hq h hh hh1) (hE q hq) j hj
  rw [iteratedFDeriv_const_smul_apply' (((physicalPlaneDephase_contDiff h).contDiffAt.mul heAt).of_le (by simp)),
    norm_smul,Real.norm_of_nonneg hh.le]
  have hp : h*(h⁻¹^N*h^(R+N))=h*h^R := by
    rw [pow_add]
    calc
      h*(h⁻¹^N*(h^R*h^N)) = (h*h^R)*(h⁻¹^N*h^N) := by ring
      _ = h*h^R := by rw [←mul_pow,inv_mul_cancel₀ hh.ne',one_pow,mul_one]
  calc
    _ ≤ h*(‖L‖*2^N*(B*h⁻¹^N)*(C*h^(R+N))) :=
      mul_le_mul_of_nonneg_left hMul hh.le
    _ = (‖L‖*2^N*B)*C*(h*(h⁻¹^N*h^(R+N))) := by ring
    _ = (‖L‖*2^N*B)*C*(h*h^R) := by rw [hp]
    _ ≤ (‖L‖*2^N*B)*C*h^R := by gcongr; exact mul_le_of_le_one_left (pow_nonneg hh.le _) hh1

end WeightedCalderon.GreenSource
