module

public import JointSliceGradient
public import SupportedSmoothExtension

/-! The actual two-variable cutoff error is smooth on every separated
source/pole product and has its true spatial support in the transition
region. Multiplication by a compact pole cutoff then gives a genuine
jointly smooth compact forcing family on the full product. Coefficient
values outside the separated regular region are unrestricted.
New proof: Codex AI. Reuses Mathlib calculus and the
attributed local-to-global zero-extension lemma. No parametrix identity,
Green comparison or L2-valued parameter differentiability is assumed. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Topology

variable {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

 theorem linearizedCutoffRemainder_joint_contDiffOn
    (U : Set (Space n)) (V : Set P) (hU : IsOpen U) (hV : IsOpen V)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U)
    (g : Space n × P → ℝ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (U ×ˢ V)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space n × P => linearizedCutoffRemainder p γ a χ (fun x => g (x,z.2)) z.1) (U ×ˢ V) := by
  have hA := NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical U hU p γ a hγ ha hne
  have hgradχ := NonlinearRegularity.gradient_contDiffOn_infty U hU χ hχ
  have hflux := hA.clm_apply hgradχ
  have hdiv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient χ z) i) x) U := by
    apply ContDiffOn.sum
    intro i hi
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hflux
    intro x hx
    exact ((hc.contDiffAt (hU.mem_nhds hx)).partialDeriv i (by simp)).contDiffWithinAt
  have hdivlift : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space n × P => ∑ i : Fin n, PDE.partialDeriv i
        (fun x => fluxDerivative p (γ x) (a x) (gradient χ x) i) z.1) (U ×ˢ V) :=
    hdiv.comp contDiffOn_fst (fun _ hz => hz.1)
  have hAlift : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space n × P => fluxDerivative p (γ z.1) (a z.1)) (U ×ˢ V) :=
    hA.comp contDiffOn_fst (fun _ hz => hz.1)
  have hχlift : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space n × P => gradient χ z.1) (U ×ˢ V) :=
    hgradχ.comp contDiffOn_fst (fun _ hz => hz.1)
  have hgslice := firstSlice_gradient_contDiffOn U V hU hV g hg
  exact (hg.neg.mul hdivlift).sub
    (contDiffOn_const.mul (hχlift.inner ℝ (hAlift.clm_apply hgslice)))

 theorem cutoffRemainder_joint_zero_off_transition
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n) (χ : Space n → ℝ)
    (B : Set (Space n)) (hB : IsOpen B) (hχone : ∀ x ∈ B, χ x = 1)
    (g : Space n × P → ℝ) (z : Space n × P) (hz : z.1 ∉ tsupport χ \ B) :
    linearizedCutoffRemainder p γ a χ (fun x => g (x,z.2)) z.1 = 0 := by
  by_cases hout : z.1 ∉ tsupport χ
  · exact linearizedCutoffRemainder_zero_off_support p γ a χ _ z.1 hout
  · have hin : z.1 ∈ B := by
      by_contra hb
      exact hz ⟨not_not.mp hout,hb⟩
    apply linearizedCutoffRemainder_zero_of_const_germ p γ a χ _ 1 z.1
    filter_upwards [hB.mem_nhds hin] with x hx
    exact hχone x hx

 theorem cutoffRemainder_compact_joint_family
    (U : Set (Space n)) (V : Set P) (hU : IsOpen U) (hV : IsOpen V)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U) (hχc : HasCompactSupport χ)
    (B : Set (Space n)) (hB : IsOpen B) (hχone : ∀ x ∈ B, χ x = 1)
    (htrans : tsupport χ \ B ⊆ U)
    (ψ : P → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ V)
    (g : Space n × P → ℝ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (U ×ˢ V)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Space n × P => ψ z.2 * linearizedCutoffRemainder p γ a χ (fun x => g (x,z.2)) z.1) ∧
    HasCompactSupport
      (fun z : Space n × P => ψ z.2 * linearizedCutoffRemainder p γ a χ (fun x => g (x,z.2)) z.1) := by
  have hK : IsCompact (tsupport χ \ B) := hχc.diff hB
  apply BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact (U ×ˢ V)
    ((tsupport χ \ B) ×ˢ tsupport ψ) (hU.prod hV) (hK.prod hψc)
    (fun z hz => ⟨htrans hz.1,hψV hz.2⟩)
  · exact (hψ.comp contDiff_snd).contDiffOn.mul
      (linearizedCutoffRemainder_joint_contDiffOn U V hU hV p γ a hγ ha hne χ hχ g hg)
  · intro z hz
    by_cases hψz : z.2 ∈ tsupport ψ
    · have hnot : z.1 ∉ tsupport χ \ B := fun h => hz ⟨h,hψz⟩
      rw [cutoffRemainder_joint_zero_off_transition p γ a χ B hB hχone g z hnot,mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hψz,zero_mul]

end WeightedCalderon.GreenSource
end
