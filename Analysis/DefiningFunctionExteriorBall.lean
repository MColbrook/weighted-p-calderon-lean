module

public import GeometricBoundary

/-! Genuine exterior balls from the actual local defining function.
A nonzero real Frechet derivative selects an actual unit direction.
The derivative's proved little-o remainder then gives exterior balls at
every sufficiently small scale. The physical domain specialization uses
its actual smooth defining-function sign, not an exterior-density field.
Author: Codex AI. Reuse: Mathlib continuous-linear
operator norm, genuine Frechet little-o estimate and Euclidean ball
geometry. No elliptic regularity or derivative modulus is assumed. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff InnerProductSpace

set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

 theorem exists_unit_positive_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (hL : L≠0) : ∃ v : E,‖v‖=1 ∧ 0<L v := by
  obtain ⟨q,hq⟩ : ∃ q : E,L q≠0 := by
    by_contra! h
    apply hL
    ext x
    exact h x
  obtain ⟨w,hw⟩ : ∃ w : E,0<L w := by
    by_cases hpos : 0<L q
    · exact ⟨q,hpos⟩
    · refine ⟨-q,?_⟩
      rw [map_neg]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hq)
  have hw0 : w≠0 := by
    rintro rfl
    simpa only [map_zero,lt_self_iff_false] using hw
  have hn : 0<‖w‖ := norm_pos_iff.mpr hw0
  let v : E := ‖w‖⁻¹ • w
  refine ⟨v,?_,?_⟩
  · dsimp only [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    exact inv_mul_cancel₀ hn.ne'
  · change 0<L (‖w‖⁻¹ • w)
    rw [map_smul]
    exact mul_pos (inv_pos.mpr hn) hw

 theorem exists_positive_ball_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → ℝ) (P : E) (L : E →L[ℝ] ℝ)
    (hρ : HasFDerivAt ρ L P) (hρ0 : ρ P=0) (hL : L≠0) :
    ∃ (v : E) (c R0 : ℝ),‖v‖=1 ∧ 0<c ∧ c≤1/4 ∧ 0<R0 ∧
      ∀ R : ℝ,0<R → R<R0 →
        ball (P+(R/2) • v) (c*R) ⊆ ball P R ∩ {y | 0<ρ y} := by
  obtain ⟨v,hv,ha⟩ := exists_unit_positive_direction L hL
  let a := L v
  have ha0 : 0<a := ha
  let c : ℝ := min (1/4) (a/(8*(‖L‖+1)))
  have hc : 0<c := lt_min (by norm_num) (div_pos ha0 (by positivity))
  have hc1 : c≤1/4 := min_le_left _ _
  have hcfrac : c≤a/(8*(‖L‖+1)) := min_le_right _ _
  have hca : ‖L‖*c≤a/8 := by
    have h := (le_div_iff₀ (by positivity : 0<8*(‖L‖+1))).mp hcfrac
    nlinarith only [h,hc.le]
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp
    (hρ.isLittleO.bound (div_pos ha0 (by norm_num : (0 : ℝ)<4)))
  refine ⟨v,c,δ,hv,hc,hc1,hδ,?_⟩
  intro R hR hRδ y hy
  have hyc : ‖y-(P+(R/2) • v)‖<c*R := by simpa only [mem_ball,dist_eq_norm] using hy
  let e := y-(P+(R/2) • v)
  have hec : ‖e‖≤c*R := hyc.le
  have hecLt : ‖e‖<c*R := hyc
  have hsplit : y-P=e+(R/2) • v := by dsimp only [e]; abel
  have hnorm : ‖y-P‖<R := by
    calc
      ‖y-P‖=‖e+(R/2) • v‖ := congrArg norm hsplit
      _ ≤ ‖e‖+‖(R/2) • v‖ := norm_add_le _ _
      _ = ‖e‖+R/2 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR (by norm_num)),hv,mul_one]
      _ < c*R+R/2 := by linarith only [hecLt]
      _ ≤ (1/4 : ℝ)*R+R/2 := add_le_add (mul_le_mul_of_nonneg_right hc1 hR.le) le_rfl
      _ < R := by linarith
  have hyδ : y∈ball P δ := by rw [mem_ball,dist_eq_norm]; exact hnorm.trans hRδ
  have hr : |ρ y-L (y-P)|≤(a/4)*‖y-P‖ := by
    simpa only [hρ0,sub_zero,Real.norm_eq_abs] using he y hyδ
  have hLe : -(‖L‖*‖e‖)≤L e := by
    have h := L.le_opNorm e
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hLee : -(a*R/8)≤L e := by
    have h1 := mul_le_mul_of_nonneg_left hec (norm_nonneg L)
    have h2 := mul_le_mul_of_nonneg_right hca hR.le
    nlinarith only [hLe,h1,h2]
  have hLs : L (y-P)=L e+(R/2)*a := by rw [hsplit,map_add,map_smul]; rfl
  have hpos : 0<ρ y := by
    have hrl := (abs_le.mp hr).1
    have hn := mul_le_mul_of_nonneg_left hnorm.le (div_nonneg ha0.le (by norm_num : (0 : ℝ)≤4))
    have hRa : 0<R*a := mul_pos hR ha0
    nlinarith only [hrl,hn,hLs,hLee,hRa]
  exact ⟨by simpa only [mem_ball,dist_eq_norm] using hnorm,hpos⟩

 theorem SmoothBoundedDomain.exists_exterior_ball_at_boundary {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (P : Space (m+1))
    (hP : P∈frontier (D.carrier : Set (Space (m+1)))) :
    ∃ (v : Space (m+1)) (c R0 : ℝ),‖v‖=1 ∧ 0<c ∧ c≤1/4 ∧ 0<R0 ∧
      ∀ R : ℝ,0<R → R<R0 →
        ball (P+(R/2) • v) (c*R) ⊆ ball P R \ (D.carrier : Set (Space (m+1))) := by
  obtain ⟨U,hPU,ρ,hρ,hρ0,hreg,hset⟩ := D.smoothBoundary P hP
  have hDeriv : HasFDerivAt ρ (fderiv ℝ ρ P) P :=
    (hρ.contDiffAt (U.isOpen.mem_nhds hPU)).differentiableAt (by simp) |>.hasFDerivAt
  have hreg' : fderiv ℝ ρ P≠0 := by
    simpa only [fderivWithin_of_isOpen U.isOpen hPU] using hreg
  obtain ⟨v,c,δ,hv,hc,hc1,hδ,hballs⟩ := exists_positive_ball_of_hasFDerivAt ρ P (fderiv ℝ ρ P)
    hDeriv hρ0 hreg'
  obtain ⟨r,hr,hBr⟩ := Metric.isOpen_iff.mp U.isOpen P hPU
  refine ⟨v,c,min δ r,hv,hc,hc1,lt_min hδ hr,?_⟩
  intro R hR hRR y hy
  have hinner := hballs R hR (hRR.trans_le (min_le_left _ _)) hy
  have hyU : y∈U := hBr ((ball_subset_ball (hRR.le.trans (min_le_right _ _))) hinner.1)
  refine ⟨hinner.1,?_⟩
  intro hyD
  have hneg : ρ y<0 := ((show y∈(U : Set (Space (m+1))) ∩ {z | ρ z<0} from
    hset ▸ ⟨hyU,hyD⟩)).2
  have hpos : 0<ρ y := hinner.2
  exact lt_asymm hpos hneg

end WeightedCalderon.WeakProblem
