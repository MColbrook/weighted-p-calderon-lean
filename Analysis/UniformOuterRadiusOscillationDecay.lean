module
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.PerturbativeDecay
import Mathlib.Tactic

/-!
Uniform Campanato decay at EVERY sufficiently small outer radius. Only the
scalar radius arguments of E and Phi are rescaled. The actual PDE is not
dilated and no weak-chain-rule certificate is assumed. The error powers
decrease because the scalar scale is at most one.

Reuses with attribution PDEAtlas Team's pinned
Campanato/PerturbativeDecay.lean (Apache 2.0), and Mathlib ordered field,
real-power and geometric-decay proofs. New scalar rescaling: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_outer_radius_oscillation_decay
    (n : ℕ) {A B D H γ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 < D) (hH : 0 ≤ H)
    (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ ρ C : ℝ,0 < ρ ∧ ρ ≤ 1 ∧ 0 < C ∧
      ∀ R : ℝ,0 < R → R ≤ ρ →
      ∀ E Φ : ℝ → ℝ,
        (∀ s,0 < s → s ≤ R → 0 ≤ E s) →
        (∀ s,0 < s → s ≤ R → 0 ≤ Φ s) →
        (∀ r s,0 < r → r ≤ s → s ≤ R → E r ≤ (s/r)^n*E s) →
        (∀ r s,0 < r → r ≤ s → s ≤ R → Φ r ≤ (s/r)^n*Φ s) →
        (∀ r s,0 < r → r ≤ s/4 → s ≤ R →
          E r ≤ A*E s+B*(s/r)^n*s^(2*γ)*(1+E s)) →
        (∀ r s,0 < r → r ≤ s/8 → s ≤ R →
          Φ r ≤ D*(r/s)^2*Φ s+H*(s/r)^n*s^(2*γ)*(1+E s)) →
        ∀ r,0 < r → r ≤ R →
          Φ r ≤ C*(r/R)^γ*(Φ R+E R+1) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hDecay⟩ :=
    PDE.Elliptic.Regularity.Campanato.exists_perturbative_oscillation_decay
      n hA hB hD hH hγ hγ2 (by norm_num : (0:ℝ)<1)
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro R hR hRρ E Φ hE hΦ hEmono hΦmono hEstep hΦstep r hr hrR
  let c := R/ρ
  have hc : 0 < c := div_pos hR hρ
  have hc1 : c ≤ 1 := (div_le_one hρ).mpr hRρ
  have hcρ : c*ρ=R := by
    dsimp only [c]
    field_simp [hρ.ne']
  have hSmall (s : ℝ) (hs : 0 < s) (hsρ : s ≤ ρ) :
      0 < c*s ∧ c*s ≤ R :=
    ⟨mul_pos hc hs,(mul_le_mul_of_nonneg_left hsρ hc.le).trans_eq hcρ⟩
  have hRatio (r s : ℝ) : (c*r)/(c*s)=r/s := by
    by_cases hs : s=0
    · simp only [hs,mul_zero,div_zero]
    · field_simp [hc.ne',hs]
  let Ehat := fun s => E (c*s)
  let Φhat := fun s => Φ (c*s)
  have hEN (s : ℝ) (hs : 0 < s) (hsρ : s ≤ ρ) : 0 ≤ Ehat s :=
    hE (c*s) (hSmall s hs hsρ).1 (hSmall s hs hsρ).2
  have hΦN (s : ℝ) (hs : 0 < s) (hsρ : s ≤ ρ) : 0 ≤ Φhat s :=
    hΦ (c*s) (hSmall s hs hsρ).1 (hSmall s hs hsρ).2
  have hEM (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) (hsρ : s ≤ ρ) :
      Ehat r ≤ (s/r)^n*Ehat s := by
    have hs : 0 < s := hr.trans_le hrs
    have hh := hEmono (c*r) (c*s) (mul_pos hc hr)
      (mul_le_mul_of_nonneg_left hrs hc.le) (hSmall s hs hsρ).2
    simpa only [hRatio] using hh
  have hΦM (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) (hsρ : s ≤ ρ) :
      Φhat r ≤ (s/r)^n*Φhat s := by
    have hs : 0 < s := hr.trans_le hrs
    have hh := hΦmono (c*r) (c*s) (mul_pos hc hr)
      (mul_le_mul_of_nonneg_left hrs hc.le) (hSmall s hs hsρ).2
    simpa only [hRatio] using hh
  have hPow (s : ℝ) (hs : 0 < s) :
      (c*s)^(2*γ) ≤ s^(2*γ) :=
    Real.rpow_le_rpow (mul_nonneg hc.le hs.le)
      (mul_le_of_le_one_left hs.le hc1) (by linarith only [hγ])
  have hEE (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s/4) (hsρ : s ≤ ρ) :
      Ehat r ≤ A*Ehat s+B*(s/r)^n*s^(2*γ)*(1+Ehat s) := by
    have hs : 0 < s := by linarith only [hr,hrs]
    have hScaled : c*r ≤ (c*s)/4 :=
      (mul_le_mul_of_nonneg_left hrs hc.le).trans_eq (by ring)
    have hh := hEstep (c*r) (c*s) (mul_pos hc hr) hScaled
      (hSmall s hs hsρ).2
    rw [hRatio] at hh
    have hNN : 0 ≤ 1+E (c*s) := by linarith only [hEN s hs hsρ]
    have hError := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hPow s hs)
        (mul_nonneg hB (pow_nonneg (div_nonneg hs.le hr.le) n))) hNN
    exact hh.trans (add_le_add le_rfl hError)
  have hΦE (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s/8) (hsρ : s ≤ ρ) :
      Φhat r ≤ D*(r/s)^2*Φhat s+H*(s/r)^n*s^(2*γ)*(1+Ehat s) := by
    have hs : 0 < s := by linarith only [hr,hrs]
    have hScaled : c*r ≤ (c*s)/8 :=
      (mul_le_mul_of_nonneg_left hrs hc.le).trans_eq (by ring)
    have hh := hΦstep (c*r) (c*s) (mul_pos hc hr) hScaled
      (hSmall s hs hsρ).2
    simp only [hRatio] at hh
    have hNN : 0 ≤ 1+E (c*s) := by linarith only [hEN s hs hsρ]
    have hError := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hPow s hs)
        (mul_nonneg hH (pow_nonneg (div_nonneg hs.le hr.le) n))) hNN
    exact hh.trans (add_le_add le_rfl hError)
  have hrc : 0 < r/c := div_pos hr hc
  have hrcρ : r/c ≤ ρ := (div_le_iff₀ hc).mpr (by
    rw [mul_comm ρ c,hcρ]
    exact hrR)
  have hh := hDecay Ehat Φhat hEN hΦN hEM hΦM hEE hΦE (r/c) hrc hrcρ
  have hCancel : c*(r/c)=r := by field_simp [hc.ne']
  have hFinalRatio : (r/c)/ρ=r/R := by rw [div_div,hcρ]
  change Φ (c*(r/c)) ≤ C*((r/c)/ρ)^γ*(Φ (c*ρ)+E (c*ρ)+1) at hh
  simpa only [hCancel,hcρ,hFinalRatio] using hh

end WeightedCalderon.CriticalRegularity
