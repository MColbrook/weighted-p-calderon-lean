module
public import PhysicalUncutDNPlaneSymbol
public import Proof.Manuscript.MovingTrace.CompactPowerSeriesTail
public import Proof.Manuscript.MovingTrace.ClassicalAngularAnnulus

/-! Actual full normalized-remainder jets are local in the genuine exterior
frequency region. The proof uses ordinary neighbourhood equality and standard
iterated Frechet derivatives; no asymptotic or jet certificate is supplied.
This is used to transfer the actual transported expansion to the uncut DN
response constructed by the native Poisson solver. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPaper CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n : ℕ}

theorem normalizedAnnulusRemainder_full_jets_eq_of_exterior_eq
    (V : Set (X n)) (hV : IsOpen V)
    (s t : X n → X n → ℂ) (b : ℕ → X n → X n → ℂ)
    (r : ℝ) (hr : r<(1/2:ℝ))
    (hEq : EqOn (Function.uncurry s) (Function.uncurry t) (V ×ˢ {ξ | r≤‖ξ‖}))
    (L j : ℕ) (h : ℝ) (hh : 0<h) (hh1 : h≤1)
    (ν p : X n) (hν : (1/2:ℝ)≤‖ν‖) (hp : p∈V) :
    iteratedFDeriv ℝ j (fun q : X n × X n => normalizedAnnulusRemainder s b L h q.2 q.1) (ν,p)=
      iteratedFDeriv ℝ j (fun q : X n × X n => normalizedAnnulusRemainder t b L h q.2 q.1) (ν,p) := by
  have hInv : 1≤h⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hh).mpr (by simpa only [one_mul] using hh1)
  have hScale : ‖ν‖≤‖h⁻¹ • ν‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
    exact le_mul_of_one_le_left (norm_nonneg ν) hInv
  let O : Set (X n × X n) := {q | q.2∈V ∧ r<‖h⁻¹ • q.1‖}
  have hO : IsOpen O := (hV.preimage continuous_snd).inter
    (isOpen_lt continuous_const ((continuous_const (y := h⁻¹)).smul continuous_fst).norm)
  have hmem : (ν,p)∈O := ⟨hp,hr.trans_le (hν.trans hScale)⟩
  have H : (fun q : X n × X n => normalizedAnnulusRemainder s b L h q.2 q.1)
      =ᶠ[nhds (ν,p)] (fun q : X n × X n => normalizedAnnulusRemainder t b L h q.2 q.1) := by
    filter_upwards [hO.mem_nhds hmem] with q hq
    have hs : s q.2 (h⁻¹ • q.1)=t q.2 (h⁻¹ • q.1) := hEq (x := (q.2,h⁻¹ • q.1)) ⟨hq.1,hq.2.le⟩
    exact congrArg (fun z : ℂ => h • z-∑ k∈Finset.range L,h^k • b k q.2 q.1) hs
  exact (H.iteratedFDeriv ℝ j).eq_of_nhds

end WeightedCalderon.GreenSource
