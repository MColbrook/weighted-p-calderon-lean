module

public import EllipticPdes.Analysis.SmoothCutoff
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Extending a smooth positive weight by a compact logarithm

This verifies the first construction in Section 3.1, source lines 664--669:
the given positive smooth weight near a compact set is replaced by exp b,
where b is globally smooth and compactly supported, without changing the
weight on a whole neighbourhood of that compact set.

The smooth cutoff theorem is reused from Alejandro Soto Franco's
EllipticPDE library, commit 216a5e796a8296878a5fe70b9bb4cfa4d0ea6538,
under Apache-2.0. That theorem reuses Mathlib's smooth separation of a
compact set and an open set. All regularity orders here are smooth ∞,
not the analytic top order in this Lean version.
-/

@[expose] public section

namespace WeightedCalderon.Extension

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compactly supported smooth cutoff equal to one on a neighbourhood,
rather than just pointwise on the prescribed compact set. -/
theorem exists_cutoff_one_near_compact [FiniteDimensional ℝ E] (K O : Set E) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (χ : E → ℝ) (V : Set E), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧
      EqOn χ (fun _ => 1) V ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨L, hLc, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, hχ, hχc, hχO, hχone, hχrange⟩ :=
    EllipticPdes.exists_contDiff_one_on_compact hLc hO hLO
  exact ⟨χ, interior L, hχ, hχc, hχO, isOpen_interior, hKL,
    fun _ hx => hLO (interior_subset hx),
    fun _ hx => hχone _ (interior_subset hx), hχrange⟩

/-- Multiplication by a cutoff supported inside the smoothness region makes
the logarithm globally smooth, even if the original weight is arbitrary
outside that region. -/
theorem contDiff_cutoff_log (O : Set E) (hO : IsOpen O) (χ γ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x) :
    ContDiff ℝ ∞ (fun x => χ x * Real.log (γ x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · exact hχ.contDiffAt.mul
      ((hγ.contDiffAt (hO.mem_nhds hx)).log (ne_of_gt (hγpos x hx)))
  · have hxχ : x ∉ tsupport χ := fun h => hx (hχO h)
    have hzero : (fun y => χ y * Real.log (γ y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_tsupport χ |>.isOpen_compl |>.mem_nhds hxχ] with y hy
      have hχy : χ y = 0 := by
        by_contra hn
        exact hy (subset_tsupport χ hn)
      simp only [hχy, zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) x)
      |>.congr_of_eventuallyEq hzero

/-- The exact compact-logarithm extension used before the Wolff construction. -/
theorem exists_compact_log_extension [FiniteDimensional ℝ E] (K O : Set E) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (γ : E → ℝ)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x) :
    ∃ (b : E → ℝ) (V : Set E), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ O ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧
      (∀ x ∈ V, Real.exp (b x) = γ x) ∧
      ContDiff ℝ ∞ (fun x => Real.exp (b x)) ∧ (∀ x, 0 < Real.exp (b x)) := by
  obtain ⟨χ, V, hχ, hχc, hχO, hV, hKV, hVO, hχone, _⟩ :=
    exists_cutoff_one_near_compact K O hK hO hKO
  let b : E → ℝ := fun x => χ x * Real.log (γ x)
  have hb : ContDiff ℝ ∞ b := contDiff_cutoff_log O hO χ γ hχ hχO hγ hγpos
  have hsupp : Function.support b ⊆ Function.support χ := by
    intro x hx
    change χ x ≠ 0
    intro hz
    exact hx (by simp only [b, hz, zero_mul])
  have htsupp : tsupport b ⊆ tsupport χ := closure_mono hsupp
  have hbc : HasCompactSupport b :=
    (show IsCompact (tsupport χ) from hχc).of_isClosed_subset (isClosed_tsupport b) htsupp
  refine ⟨b, V, hb, hbc, htsupp.trans hχO, hV, hKV, hVO, ?_, hb.exp, ?_⟩
  · intro x hx
    dsimp [b]
    rw [hχone hx, one_mul, Real.exp_log (hγpos x (hVO hx))]
  · exact fun x => Real.exp_pos _

end WeightedCalderon.Extension
