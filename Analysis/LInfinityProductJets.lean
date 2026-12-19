module

public import TestJetAlgebra
public import PhysicalPeriodicJets

/-!
# Genuine all-word L-infinity product jets and scaled budgets

The product rows are the finite classical Leibniz expansion in actual
L-infinity classes. No finite-measure assumption is used. Compact smooth
cutoff jets have a concrete finite norm sum controlling every ordered word.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev Distributions

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

def topProductJets (A B : List (Fin n) → DerivLp n ∞ univ) (α : List (Fin n)) :
    DerivLp n ∞ univ :=
  ((derivativeSplits α).map fun q => A q.1 • B q.2).sum

theorem coe_top_list_sum_ae {ι : Type*} (L : List ι) (F : ι → DerivLp n ∞ univ) :
    ((L.map F).sum : Space n → ℝ) =ᵐ[domainMeasure n univ]
      fun x => (L.map fun q => (F q : Space n → ℝ) x).sum := by
  induction L with
  | nil =>
    filter_upwards [Lp.coeFn_zero ℝ ∞ (domainMeasure n univ)] with x hx
    simpa only [List.map_nil, List.sum_nil, Pi.zero_apply] using hx
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (F q) (L.map F).sum, ih] with x hx hy
    rw [hx, Pi.add_apply, hy]

theorem topProductJets_ae
    (f g : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (A B : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : Space n → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β f)
    (hB : ∀ β, (B β : Space n → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β g)
    (α : List (Fin n)) :
    (topProductJets A B α : Space n → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv α (fun x => f x * g x) := by
  filter_upwards [coe_top_list_sum_ae (derivativeSplits α) (fun q => A q.1 • B q.2),
    ae_all_iff.2 hA, ae_all_iff.2 hB,
    ae_all_iff.2 (fun q : List (Fin n) × List (Fin n) =>
      Lp.coeFn_lpSMul (r := (∞ : ENNReal)) (A q.1) (B q.2))]
      with x hs ha hb hm
  change ((derivativeSplits α).map fun q => A q.1 • B q.2).sum x = _
  rw [hs, SobolevSpace.iteratedPartialDeriv_mul_eq_sum_split α f g hf hg]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [hm q, Pi.smul_apply', smul_eq_mul, ha q.1, hb q.2]

theorem scaled_top_list_sum_norm_bound {ι : Type*} (L : List ι)
    (F : ι → DerivLp n ∞ univ) (s B : ℝ) (hs : 0 ≤ s)
    (hF : ∀ q ∈ L, s * ‖F q‖ ≤ B) :
    s * ‖(L.map F).sum‖ ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ s * ‖F q‖ + s * ‖(L.map F).sum‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
      _ ≤ B + (L.length : ℝ) * B := add_le_add (hF q (by simp)) (ih fun q hq => hF q (by simp [hq]))
      _ = _ := by ring

theorem topProductJets_scaled_norm (h : ℝ) (hh : 0 ≤ h)
    (A B : List (Fin n) → DerivLp n ∞ univ) (α : List (Fin n))
    (K L : ℝ) (hK : 0 ≤ K)
    (hA : ∀ β : List (Fin n), β.length ≤ α.length → h ^ β.length * ‖A β‖ ≤ K)
    (hB : ∀ β : List (Fin n), β.length ≤ α.length → h ^ β.length * ‖B β‖ ≤ L) :
    h ^ α.length * ‖topProductJets A B α‖ ≤ (2 : ℝ) ^ α.length * K * L := by
  have hterms (q : List (Fin n) × List (Fin n)) (hq : q ∈ derivativeSplits α) :
      h ^ α.length * ‖A q.1 • B q.2‖ ≤ K * L := by
    have hl := derivativeSplits_length hq
    have hp : h ^ α.length = h ^ q.1.length * h ^ q.2.length := by
      rw [← pow_add, hl]
    calc
      _ ≤ h ^ α.length * (‖A q.1‖ * ‖B q.2‖) :=
        mul_le_mul_of_nonneg_left (Lp.norm_smul_le _ _) (pow_nonneg hh _)
      _ = (h ^ q.1.length * ‖A q.1‖) * (h ^ q.2.length * ‖B q.2‖) := by rw [hp]; ring
      _ ≤ K * L := mul_le_mul (hA q.1 (by omega)) (hB q.2 (by omega))
        (mul_nonneg (pow_nonneg hh _) (norm_nonneg _)) hK
  exact (scaled_top_list_sum_norm_bound (derivativeSplits α) _ _ (K * L)
    (pow_nonneg hh _) hterms).trans_eq (by rw [length_derivativeSplits]; norm_cast; ring)

def compactTopJetSum (ψ : NativeTest n) (r : ℕ) : ℝ :=
  ∑ a : DerivIndex n r, ‖testJetTop (asGlobalTest ψ) a.toList‖

theorem compactTopJetSum_nonneg (ψ : NativeTest n) (r : ℕ) : 0 ≤ compactTopJetSum ψ r :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem testJetTop_word_perm (ψ : NativeTest n) {α β : List (Fin n)} (hp : α.Perm β) :
    testJetTop (asGlobalTest ψ) α = testJetTop (asGlobalTest ψ) β := by
  apply Lp.ext
  filter_upwards [testJetTop_ae (asGlobalTest ψ) α, testJetTop_ae (asGlobalTest ψ) β] with x hx hy
  rw [hx, hy]
  exact congrFun (SobolevSpace.iteratedPartialDeriv_congr_perm_smooth ψ.contDiff hp) x

theorem testJetTop_word_norm_le (ψ : NativeTest n) (r : ℕ) (β : List (Fin n)) (hβ : β.length ≤ r) :
    ‖testJetTop (asGlobalTest ψ) β‖ ≤ compactTopJetSum ψ r := by
  let a := derivIndexOfList β hβ
  have hp : a.toList.Perm β := derivIndexOfList_toList_perm β hβ
  rw [← testJetTop_word_perm ψ hp]
  exact Finset.single_le_sum (fun a _ => norm_nonneg (testJetTop (asGlobalTest ψ) a.toList))
    (Finset.mem_univ a)

theorem testJetTop_append_scaled_norm_le (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (ψ : NativeTest n) (r : ℕ) (β σ : List (Fin n)) (hβ : β.length ≤ r) (hσ : σ.length ≤ 2) :
    h ^ β.length * ‖testJetTop (asGlobalTest ψ) (β ++ σ)‖ ≤ compactTopJetSum ψ (r + 2) := by
  calc
    _ ≤ 1 * ‖testJetTop (asGlobalTest ψ) (β ++ σ)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hh hh1) (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact testJetTop_word_norm_le ψ (r + 2) (β ++ σ) (by simp only [List.length_append]; omega)


end WeightedCalderon.Friedrichs
