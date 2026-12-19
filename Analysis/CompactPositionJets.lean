module

public import JointFluxLocalization

/-! Actual compact first-jet budget from genuine local C1 regularity.
A true compact-neighborhood cutoff constructs a global C1 representative
agreeing on an entire neighborhood. Its compactly supported Frechet
derivative has a genuine uniform bound. Equality of germs identifies the
REAL local derivative; no derivative budget/extension certificate is
supplied. One positive constant controls both value and derivative on K.
This is geometry calculus, not a nonlinear state regularity theorem.
Reuse attributed actual smooth compact separation, finite-order cutoff
extension and Mathlib compact-support derivative calculus.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_compact_C1_jet_bound
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K O : Set E) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (F : E → G) (hF : ContDiffOn ℝ 1 F O) :
    ∃ B : ℝ,0 < B ∧ ∀ x ∈ K,‖F x‖≤B ∧ ‖fderiv ℝ F x‖≤B := by
  obtain ⟨χ,V,hχ,hχc,hχO,hV,hKV,_hVO,hχone,_hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact K O hK hO hKO
  let T : E×ℝ → G := fun z => F z.1
  have hT : ContDiffOn ℝ 1 T (O ×ˢ (univ : Set ℝ)) :=
    hF.comp contDiff_fst.contDiffOn (fun z hz => hz.1)
  have hcut : ContDiff ℝ 1 (fun x => χ x • F x) := by
    convert! (contDiff_one_position_cutoff_smul O hO χ (hχ.of_le (by simp)) hχO T hT).comp
      (contDiff_id.prodMk (contDiff_const : ContDiff ℝ 1 (fun _ : E => (0 : ℝ)))) using 1
  have hsupport : HasCompactSupport (fun x => χ x • F x) := hχc.smul_right
  obtain ⟨B0,hB0⟩ := hcut.continuous.bounded_above_of_compact_support hsupport
  obtain ⟨B1,hB1⟩ := (hcut.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hsupport.fderiv (𝕜 := ℝ))
  let B : ℝ := max (max B0 B1) 1
  have h0 : B0≤B := (le_max_left B0 B1).trans (le_max_left _ _)
  have h1 : B1≤B := (le_max_right B0 B1).trans (le_max_left _ _)
  refine ⟨B,lt_max_of_lt_right one_pos,?_⟩
  intro x hx
  have heq : (fun y => χ y • F y)=ᶠ[nhds x] F := by
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    rw [hχone hy,one_smul]
  constructor
  · have hb := hB0 x
    rw [hχone (hKV hx),one_smul] at hb
    exact hb.trans h0
  · rw [← heq.fderiv_eq]
    exact (hB1 x).trans h1

end WeightedCalderon.CriticalRegularity
