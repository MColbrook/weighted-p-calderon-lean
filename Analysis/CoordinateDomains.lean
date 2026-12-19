module

public import CoordinateAverage

/-!
# Actual fixed-domain margins for the corrected coordinates

Compactness gives positive uniform margins. Global O(h) closeness of
the actual forward and inverse maps then proves source (5.8) on fixed
domains. No domain-containment bridge is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

theorem uniform_margin_of_compact_image {E F : Type} [TopologicalSpace E]
    [NormedAddCommGroup F] (K : Set E) (hK : IsCompact K) (g : E → F) (hg : Continuous g)
    (V : Set F) (hV : IsOpen V) (hKV : MapsTo g K V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : F, ‖y - g x‖ < δ → y ∈ V := by
  let S : Set (E × F) := {z | g z.1 + z.2 ∈ V}
  have hS : IsOpen S := hV.preimage ((hg.comp continuous_fst).add continuous_snd)
  have hsub : K ×ˢ ({0} : Set F) ⊆ S := by
    rintro ⟨x, e⟩ ⟨hx, he⟩
    have he0 : e = 0 := mem_singleton_iff.mp he
    subst e
    simpa only [S, Set.mem_setOf_eq, add_zero] using hKV hx
  obtain ⟨A, B, _, hB, hKA, h0B, hAB⟩ :=
    generalized_tube_lemma hK isCompact_singleton hS hsub
  have hz : (0 : F) ∈ B := h0B (mem_singleton _)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hz)
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  have he : y - g x ∈ B := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
  have hmem : g x + (y - g x) ∈ V := by
    change (x, y - g x) ∈ S
    exact hAB ⟨hKA hx, he⟩
  convert! hmem using 1
  abel

theorem correctedFlattenInverse_average_bound (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (B : ℝ)
    (hbound : ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 → ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      ‖correctedFlatten n p hp h ell theta x - euclideanAverageCLM n p x‖ ≤ |h| * B)
    (h : ℝ) (hh : h ≠ 0) (hh1 : |h| ≤ 1) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖correctedFlattenInverse n p hp ell theta C h hh hsmall y - euclideanAverageInverseCLM n p y‖ ≤
      |h| * (‖euclideanAverageInverseCLM n p‖ * B) := by
  let x := correctedFlattenInverse n p hp ell theta C h hh hsmall y
  have hx : correctedFlatten n p hp h ell theta x = y := correctedFlatten_right_inverse n p hp ell theta C h hh hsmall y
  have hleft : euclideanAverageInverseCLM n p (euclideanAverageCLM n p x) = x :=
    (euclideanAverageLinearEquiv n p hp).left_inv x
  have heq : x - euclideanAverageInverseCLM n p y =
      euclideanAverageInverseCLM n p (euclideanAverageCLM n p x - y) := by rw [map_sub, hleft]
  have hnorm : ‖euclideanAverageCLM n p x - y‖ = ‖correctedFlatten n p hp h ell theta x - euclideanAverageCLM n p x‖ := by
    calc
      _ = ‖euclideanAverageCLM n p x - correctedFlatten n p hp h ell theta x‖ :=
        congrArg (fun z => ‖euclideanAverageCLM n p x - z‖) hx.symm
      _ = _ := norm_sub_rev _ _
  change ‖x - euclideanAverageInverseCLM n p y‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖euclideanAverageInverseCLM n p‖ * ‖euclideanAverageCLM n p x - y‖ :=
      (euclideanAverageInverseCLM n p).le_opNorm _
    _ = ‖euclideanAverageInverseCLM n p‖ * ‖correctedFlatten n p hp h ell theta x - euclideanAverageCLM n p x‖ := by rw [hnorm]
    _ ≤ ‖euclideanAverageInverseCLM n p‖ * (|h| * B) :=
      mul_le_mul_of_nonneg_left (hbound h hh hh1 x) (norm_nonneg _)
    _ = _ := by ring

theorem correctedFlatten_fixed_domains (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (hellc : HasUniformCompactSlowSupport ell) (hthetac : HasUniformCompactSlowSupport theta)
    (K A V B : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) (hA : IsCompact A)
    (hV : IsOpen V) (hB : IsOpen B)
    (hKV : MapsTo (euclideanAverageCLM n p) K V)
    (hAB : MapsTo (euclideanAverageInverseCLM n p) A B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ C.radius ∧ ∀ h : ℝ, ∀ hh : 0 < h, h < ε →
      MapsTo (correctedFlatten n p hp h ell theta) K V ∧
      IsCompact (correctedFlatten n p hp h ell theta '' K) ∧
      ∀ hsmall : |h| < C.radius,
        MapsTo (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall) A B ∧
        IsCompact (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall '' A) := by
  obtain ⟨Q, hQ, hbound⟩ := correctedFlatten_uniform_average_bound n p hp ell theta
    C.ell_smooth C.theta_smooth hellc hthetac
  let Qi := ‖euclideanAverageInverseCLM n p‖ * Q
  have hQi : 0 ≤ Qi := mul_nonneg (norm_nonneg _) hQ
  obtain ⟨δf, hδf, hmarginf⟩ := uniform_margin_of_compact_image K hK
    (euclideanAverageCLM n p) (euclideanAverageCLM n p).continuous V hV hKV
  obtain ⟨δi, hδi, hmargini⟩ := uniform_margin_of_compact_image A hA
    (euclideanAverageInverseCLM n p) (euclideanAverageInverseCLM n p).continuous B hB hAB
  let ε := min C.radius (min 1 (min (δf / (Q + 1)) (δi / (Qi + 1))))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min C.radius_pos (lt_min zero_lt_one
      (lt_min (div_pos hδf (by linarith)) (div_pos hδi (by linarith))))
  have hεR : ε ≤ C.radius := min_le_left _ _
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεf : ε ≤ δf / (Q + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεi : ε ≤ δi / (Qi + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε, hεR, fun h hh hs => ?_⟩
  have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh]; exact (lt_of_lt_of_le hs hε1).le
  have hprodF : h * (Q + 1) < δf :=
    (lt_div_iff₀ (by linarith : 0 < Q + 1)).mp (lt_of_lt_of_le hs hεf)
  have hprodI : h * (Qi + 1) < δi :=
    (lt_div_iff₀ (by linarith : 0 < Qi + 1)).mp (lt_of_lt_of_le hs hεi)
  have hcloseF : |h| * Q < δf := by rw [abs_of_pos hh]; nlinarith
  have hcloseI : |h| * Qi < δi := by rw [abs_of_pos hh]; nlinarith
  refine ⟨?_, hK.image (correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth).continuous, ?_⟩
  · intro x hx
    exact hmarginf x hx _ ((hbound h hh.ne' hh1 x).trans_lt hcloseF)
  · intro hsmall
    refine ⟨?_, hA.image (correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall).continuous⟩
    intro y hy
    exact hmargini y hy _ ((correctedFlattenInverse_average_bound n p hp ell theta C Q hbound
      h hh.ne' hh1 hsmall y).trans_lt hcloseI)

end

end WeightedCalderon.Profile
