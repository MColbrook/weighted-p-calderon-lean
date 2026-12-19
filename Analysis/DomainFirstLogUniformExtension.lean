module
public import SmoothWeightGlobalExtension
public import LocalWeightApproximation
public import CappedBoundaryBarrierCalculus

/-! Uniform FIRST-log budgets on the actual domain, obtained from genuine
positive coefficient value and first-gradient bounds. Each smooth logarithm
extension is constructed individually; no uniform outside-domain support,
higher derivative, extension selection or smooth-family hypothesis is used.
Actual all-W01p weak equations are preserved under AE coefficient equality.
Codex AI; reuse the attributed compact logarithm
construction, actual exponential-gradient calculus and Mathlib order proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_domain_first_log_extension_with_uniform_budgets
    {n : ℕ} (D : SmoothBoundedDomain n)
    (c C N : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0≤N) :
    ∃ J0 J1 : ℝ,0≤J0 ∧ 0≤J1 ∧
      ∀ (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ),
      (∀ x∈D.carrier,c≤γ x ∧ γ x≤C ∧ ‖gradient γ x‖≤N) →
      ∃ (b : Space n → ℝ) (V : Set (Space n)),
        ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ IsOpen V ∧
        closure (D.carrier : Set (Space n))⊆V ∧
        (∀ x∈V,Real.exp (b x)=γ x) ∧
        (∀ x∈D.carrier,|b x|≤J0) ∧
        (∀ x∈D.carrier,‖gradient b x‖≤J1) := by
  let J0 := |Real.log c|+|Real.log C|
  let J1 := N/c
  refine ⟨J0,J1,by dsimp[J0]; positivity,div_nonneg hN hc.le,?_⟩
  intro γ hγ hBand
  obtain ⟨b,V,hb,hbc,hV,hcl,hMatch⟩ :=
    Profile.exists_smoothPositiveWeight_compact_log_extension
      D.carrier γ hγ (closure (D.carrier : Set (Space n)))
      D.bounded.isCompact_closure Subset.rfl
  have hValue (x : Space n) (hx : x∈D.carrier) : |b x|≤J0 := by
    obtain ⟨hlo,hhi,_⟩ := hBand x hx
    have hpos : 0<γ x := hc.trans_le hlo
    have hLog : b x=Real.log (γ x) := by
      rw [←hMatch x (hcl (subset_closure hx)),Real.log_exp]
    have hlow : Real.log c≤b x := by
      rw [hLog]
      exact Real.log_le_log hc hlo
    have hhigh : b x≤Real.log C := by
      rw [hLog]
      exact Real.log_le_log hpos hhi
    apply abs_le.mpr
    dsimp[J0]
    constructor <;> linarith [le_abs_self (Real.log c),neg_abs_le (Real.log c),
      le_abs_self (Real.log C),neg_abs_le (Real.log C),
      abs_nonneg (Real.log c),abs_nonneg (Real.log C)]
  have hGradient (x : Space n) (hx : x∈D.carrier) : ‖gradient b x‖≤J1 := by
    obtain ⟨hlo,hhi,hg⟩ := hBand x hx
    have hGerm : (fun y => Real.exp (b y))=ᶠ[𝓝 x] γ := by
      filter_upwards [hV.mem_nhds (hcl (subset_closure hx))] with y hy
      exact hMatch y hy
    have hGrad : gradient γ x=γ x • gradient b x := by
      change (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ γ x)=_
      rw [←hGerm.fderiv_eq]
      change gradient (fun y => Real.exp (b y)) x=_
      rw [gradient_exp_of_differentiableAt b x (hb.differentiable (by simp) x),
        hMatch x (hcl (subset_closure hx))]
    have hNorm : γ x*‖gradient b x‖≤N := by
      rw [hGrad,norm_smul,Real.norm_eq_abs,abs_of_pos (hc.trans_le hlo)] at hg
      exact hg
    change ‖gradient b x‖≤N/c
    apply (le_div_iff₀ hc).2
    calc
      ‖gradient b x‖*c ≤ ‖gradient b x‖*γ x :=
        mul_le_mul_of_nonneg_left hlo (norm_nonneg _)
      _ ≤ N := by simpa only [mul_comm] using hNorm
  exact ⟨b,V,hb,hbc,hV,hcl,hMatch,hValue,hGradient⟩

theorem actual_weak_solution_weight_congr_ae
    {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ κ u : Space n → ℝ) (g : Space n → Space n)
    (heq : γ=ᵐ[domainMeasure Ω]κ)
    (hu : IsWeakSolution Ω p γ u g) :
    IsWeakSolution Ω p κ u g := by
  refine ⟨hu.1,hu.2.1,?_⟩
  intro φ h hm ht
  have he : fluxPairDensity p γ g h=ᵐ[domainMeasure Ω]fluxPairDensity p κ g h := by
    filter_upwards [heq] with x hx
    simp only [fluxPairDensity,hx]
  exact ⟨(hu.2.2 φ h hm ht).1.congr he,
    (integral_congr_ae he).symm.trans (hu.2.2 φ h hm ht).2⟩

end WeightedCalderon.CriticalRegularity
