module

public import CRSolver
public import SourceExtension

/-!
# Local smooth Cauchy--Riemann solvability near a compact set

This is the local analytic construction used in Proposition 3.1 and the
finite approximation lemma. The right side is only assumed smooth on its
given open domain. A compact cutoff supplies Schwartz forcing for the
explicit Fourier solution. A second cutoff makes the solution compactly
supported while preserving its equation on an open neighbourhood of the
whole prescribed compact set. All coordinates, including transverse
parameters, have joint C-infinity regularity.
-/

@[expose] public section

namespace WeightedCalderon.CR

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem contDiff_cutoff_mul_complex
    (O : Set (EuclideanSpace ℝ ι)) (hO : IsOpen O)
    (χ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ (fun x => (χ x : ℂ) * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · exact (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul
      (hf.contDiffAt (hO.mem_nhds hx))
  · have hxχ : x ∉ tsupport χ := fun h => hx (hχO h)
    have hzero : (fun y => (χ y : ℂ) * f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_tsupport χ |>.isOpen_compl |>.mem_nhds hxχ] with y hy
      have hχy : χ y = 0 := by
        by_contra hn
        exact hy (subset_tsupport χ hn)
      simp only [hχy, Complex.ofReal_zero, zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ ι => (0 : ℂ)) x)
      |>.congr_of_eventuallyEq hzero

omit [Fintype ι] [DecidableEq ι] in
theorem hasCompactSupport_cutoff_mul_complex
    (χ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℂ)
    (hχc : HasCompactSupport χ) : HasCompactSupport (fun x => (χ x : ℂ) * f x) := by
  apply hχc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx
  change χ x ≠ 0
  intro hz
  exact hx (by simp only [hz, Complex.ofReal_zero, zero_mul])

/-- Full local solvability with compactly supported slow-variable solution,
on a neighbourhood of any compact subset of the original smooth domain. -/
theorem exists_compact_smooth_dbar_eq_near_compact
    (K O : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (f : EuclideanSpace ℝ ι → ℂ) (hf : ContDiffOn ℝ ∞ f O)
    (a b : ι) (hab : a ≠ b) :
    ∃ (u : EuclideanSpace ℝ ι → ℂ) (V : Set (EuclideanSpace ℝ ι)),
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧
      ∀ x ∈ V, dbar (EuclideanSpace.basisFun ι ℝ a) (EuclideanSpace.basisFun ι ℝ b) u x = f x := by
  obtain ⟨χ, U, hχ, hχc, hχO, hU, hKU, hUO, hχone, _⟩ :=
    Extension.exists_cutoff_one_near_compact K O hK hO hKO
  let g : EuclideanSpace ℝ ι → ℂ := fun x => (χ x : ℂ) * f x
  have hg : ContDiff ℝ ∞ g := contDiff_cutoff_mul_complex O hO χ f hχ hχO hf
  have hgc : HasCompactSupport g := hasCompactSupport_cutoff_mul_complex χ f hχc
  obtain ⟨u, hu, hsol⟩ := exists_smooth_dbar_eq_compact g hg hgc a b hab
  obtain ⟨η, V, hη, hηc, hηU, hV, hKV, hVU, hηone, _⟩ :=
    Extension.exists_cutoff_one_near_compact K U hK hU hKU
  let v : EuclideanSpace ℝ ι → ℂ := fun x => (η x : ℂ) * u x
  have hv : ContDiff ℝ ∞ v := (Complex.ofRealCLM.contDiff.comp hη).mul hu
  have hvc : HasCompactSupport v := hasCompactSupport_cutoff_mul_complex η u hηc
  refine ⟨v, V, hv, hvc, hV, hKV, hVU.trans hUO, fun x hx => ?_⟩
  have heq : v =ᶠ[𝓝 x] u := by
    filter_upwards [hV.mem_nhds hx] with y hy
    dsimp only [v]
    rw [hηone hy, Complex.ofReal_one, one_mul]
  unfold dbar
  rw [heq.fderiv_eq]
  change dbar _ _ u x = f x
  rw [hsol]
  dsimp only [g]
  rw [hχone (hVU hx), Complex.ofReal_one, one_mul]

end

end WeightedCalderon.CR
