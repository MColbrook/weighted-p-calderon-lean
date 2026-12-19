module
public import SecondVariation
public import CompactSmoothQuadraticRemainder
public import SmoothCompactFunctionGerm
/-! AI mathematical companion for the uniform compact-support assertion D023.
The actual flux is localized away from zero; constants precede all vectors
and parameters. Existing flux differentiation, plateau, and compact Taylor
proofs are reused with their original attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set Metric Filter
open scoped Topology InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_uniform_flux_quadratic_remainder_off_zero
    (p d M : ℝ) (hd : 0 < d) (hM : 0 < M) :
    ∃ r > 0, ∃ C > 0, ∀ a b : E, d ≤ ‖a‖ → ‖a‖ ≤ M → ‖b‖ ≤ M →
      ∀ t : ℝ, |t| ≤ r →
      ‖flux p 1 (a + t • b) - flux p 1 a - t • (fluxDerivative p 1 a b)‖
        ≤ C * t^2 := by
  let S : Set E := {x | x ≠ 0}
  let A : Set E := closedBall 0 (2*M+1) ∩ {x | d/2 ≤ ‖x‖}
  have hS : IsOpen S := isOpen_ne
  have hA : IsCompact A := (isCompact_closedBall (0 : E) (2*M+1)).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hAS : A ⊆ S := by
    intro x hx he
    have hz : d/2 ≤ ‖x‖ := hx.2
    simp only [he,norm_zero] at hz
    linarith
  obtain ⟨η,hη,hηc,hηS,hηone⟩ :=
    CalderonN.Elliptic.exists_plateau_cutoff hS hA hAS
  let g : E → E := fun x => η x • flux p 1 x
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ S
    · exact hη.contDiffAt.smul (contDiffAt_flux p 1 x hx)
    · have hn : x ∉ tsupport η := fun h => hx (hηS h)
      have he : g =ᶠ[𝓝 x] fun _ => (0 : E) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hn] with y hy
        simp only [g,image_eq_zero_of_notMem_tsupport hy,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hGerm (x : E) (hx : x ∈ A) : g =ᶠ[𝓝 x] flux p 1 :=
    (hηone x hx).mono (fun y hy => by simp only [g,hy,one_smul])
  obtain ⟨C,hC,hTaylor⟩ := DistributionRegularity.exists_compact_convex_smooth_quadratic_remainder
    univ (closedBall (0 : E) (2*M+1)) isOpen_univ
    (isCompact_closedBall _ _) (convex_closedBall _ _) (subset_univ _) g hg.contDiffOn
  let r := min 1 (d/(2*(M+1)))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hd (by positivity))
  refine ⟨r,hr,C*(M+1)^2,by positivity,?_⟩
  intro a b ha haM hb t ht
  have ht1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
  have htd : |t| ≤ d/(2*(M+1)) := ht.trans (min_le_right _ _)
  have htb : ‖t • b‖ ≤ d/2 := by
    rw [norm_smul,Real.norm_eq_abs]
    calc |t| *‖b‖ ≤ |t| *(M+1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
         _ ≤ (d/(2*(M+1)))*(M+1) := mul_le_mul_of_nonneg_right htd (by positivity)
         _ = d/2 := by field_simp <;> ring
  have htbM : ‖t • b‖ ≤ M := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_right ht1 hM.le)
  have haA : a ∈ A := by
    refine ⟨?_,?_⟩
    · simp only [mem_closedBall,dist_zero_right]; linarith
    · change d/2 ≤ ‖a‖; linarith
  have hyA : a+t•b ∈ A := by
    refine ⟨?_,?_⟩
    · simp only [mem_closedBall,dist_zero_right]
      exact (norm_add_le _ _).trans (by linarith)
    · change d/2 ≤ ‖a+t•b‖
      have htri := norm_sub_le (a+t•b) (t•b)
      simp only [add_sub_cancel_right] at htri
      linarith
  have hTaylor' := hTaylor a haA.1 (a+t•b) hyA.1
  have heD : fderiv ℝ g a = fluxDerivative p 1 a :=
    (hGerm a haA).fderiv_eq.trans (fderiv_flux p 1 a (hAS haA))
  rw [(hGerm a haA).eq_of_nhds,(hGerm (a+t•b) hyA).eq_of_nhds,heD] at hTaylor'
  simp only [add_sub_cancel_left,map_smul] at hTaylor'
  calc _ ≤ C*‖t•b‖^2 := hTaylor'
       _ = C*t^2*‖b‖^2 := by rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]; ring
       _ ≤ C*(M+1)^2*t^2 := by
         have hb2 : ‖b‖^2 ≤ (M+1)^2 := by nlinarith [norm_nonneg b]
         calc C*t^2*‖b‖^2 ≤ C*t^2*(M+1)^2 :=
                mul_le_mul_of_nonneg_left hb2 (mul_nonneg hC.le (sq_nonneg _))
              _ = _ := by ring

end WeightedCalderon
end
