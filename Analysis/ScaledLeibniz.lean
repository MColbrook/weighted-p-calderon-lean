module

public import CompactTestMultiplier
public import PDE.Spaces.Sobolev.Calculus.Product.ClassicalLeibniz
public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.DerivativeSplits

/-!
# Actual all-order scaled Leibniz commutators

The jets below are actual derivatives of actual compact smooth functions
in genuine L2 and L-infinity classes. PDEAtlas Team's exact Leibniz rule
and its unique principal split identify the commutator. Every remaining
term differentiates the coefficient, which saves one state derivative.
The resulting bound is uniform under the displayed scaled jet caps.
Reused proofs: PDEAtlas Team, Apache-2.0, immutable selective-port pin.
New norm assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem iteratedPartialDeriv_append_left (α δ : List (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    PDE.iteratedPartialDeriv α (PDE.iteratedPartialDeriv δ f) = PDE.iteratedPartialDeriv (α ++ δ) f := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    change PDE.partialDeriv i (PDE.iteratedPartialDeriv α (PDE.iteratedPartialDeriv δ f)) = _
    rw [ih]
    rfl

def jetTest (φ : GlobalTest n) (δ : List (Fin n)) : GlobalTest n :=
  ⟨{ toFun := PDE.iteratedPartialDeriv δ φ.1.toFun
     contDiff' := PDE.contDiff_top_iteratedPartialDeriv φ.1.contDiff δ
     hasCompactSupport' := SobolevSpace.hasCompactSupport_iteratedPartialDeriv φ.1.hasCompactSupport δ
     tsupport_subset' := subset_univ _ }, subset_univ _⟩

theorem testJetLp_jetTest (φ : GlobalTest n) (δ α : List (Fin n)) :
    testJetLp (jetTest φ δ) α = testJetLp φ (α ++ δ) := by
  apply Lp.ext
  filter_upwards [testJetLp_ae (jetTest φ δ) α, testJetLp_ae φ (α ++ δ)] with x hx hy
  rw [hx, hy]
  exact congrFun (iteratedPartialDeriv_append_left α δ φ.1.toFun) x

theorem testJetLp_word_commute (φ : GlobalTest n) (α δ : List (Fin n)) :
    testJetLp φ (α ++ δ) = testJetLp φ (δ ++ α) := by
  apply Lp.ext
  filter_upwards [testJetLp_ae φ (α ++ δ), testJetLp_ae φ (δ ++ α)] with x hx hy
  rw [hx, hy]
  exact congrFun (SobolevSpace.iteratedPartialDeriv_congr_perm_smooth φ.1.contDiff (show (α ++ δ).Perm (δ ++ α) from List.perm_append_comm)) x

theorem coe_list_sum_ae {ι : Type*} (L : List ι) (F : ι → L2Row n) :
    ((L.map F).sum : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      fun x ↦ (L.map fun q ↦ (F q : EuclideanSpace ℝ (Fin n) → ℝ) x).sum := by
  induction L with
  | nil =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure n univ)] with x hx
    simpa only [List.map_nil, List.sum_nil, Pi.zero_apply] using hx
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (F q) (L.map F).sum, ih] with x hx hy
    rw [hx, Pi.add_apply, hy]

theorem testJetLp_product_word (χ φ : GlobalTest n) (α : List (Fin n)) :
    testJetLp (productTest χ φ) α =
      ((derivativeSplits α).map fun q ↦ testJetTop χ q.1 • testJetLp φ q.2).sum := by
  apply Lp.ext
  filter_upwards [testJetLp_ae (productTest χ φ) α,
    coe_list_sum_ae (derivativeSplits α) (fun q ↦ testJetTop χ q.1 • testJetLp φ q.2),
    ae_all_iff.2 (fun β : List (Fin n) ↦ testJetTop_ae χ β),
    ae_all_iff.2 (fun γ : List (Fin n) ↦ testJetLp_ae φ γ),
    ae_all_iff.2 (fun q : List (Fin n) × List (Fin n) ↦
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testJetTop χ q.1) (testJetLp φ q.2))]
      with x hx hs ha hu hm
  rw [hx, hs]
  change PDE.iteratedPartialDeriv α (fun y ↦ χ.1.toFun y * φ.1.toFun y) x = _
  rw [SobolevSpace.iteratedPartialDeriv_mul_eq_sum_split α χ.1.toFun φ.1.toFun χ.1.contDiff φ.1.contDiff]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [hm q, Pi.smul_apply', smul_eq_mul, ha q.1, hu q.2]

theorem testJetLp_product_commutator (χ φ : GlobalTest n) (α : List (Fin n)) :
    testJetLp (productTest χ φ) α - testJetTop χ [] • testJetLp φ α =
      (((derivativeSplits α).tail).map fun q ↦ testJetTop χ q.1 • testJetLp φ q.2).sum := by
  have hhead : ([], α) ∈ (derivativeSplits (n := n) α).head? := by
    simp [derivativeSplits_head?]
  have hcons : ([], α) :: (derivativeSplits (n := n) α).tail = derivativeSplits α := List.cons_head?_tail hhead
  rw [testJetLp_product_word, ← hcons, List.map_cons, List.sum_cons]
  simp

theorem scaled_list_sum_norm_bound {ι : Type*} (L : List ι) (F : ι → L2Row n)
    (s B : ℝ) (hs : 0 ≤ s) (hF : ∀ q ∈ L, s * ‖F q‖ ≤ B) :
    s * ‖(L.map F).sum‖ ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ s * ‖F q‖ + s * ‖(L.map F).sum‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
      _ ≤ B + (L.length : ℝ) * B := add_le_add (hF q (by simp)) (ih fun q hq ↦ hF q (by simp [hq]))
      _ = _ := by ring

/-- A nonprincipal coefficient split saves one derivative of the state. -/
theorem tail_split_state_order (α δ : List (Fin n)) (q : List (Fin n) × List (Fin n))
    (hq : q ∈ (derivativeSplits α).tail) :
    (q.2 ++ δ).length ≤ α.length + δ.length - 1 := by
  have hl := derivativeSplits_length (List.mem_of_mem_tail hq)
  have hn := derivativeSplits_tail_first_ne_nil α q hq
  have hp : 0 < q.1.length := List.length_pos_iff.mpr hn
  simp only [List.length_append]
  omega

theorem scaled_product_commutator_bound (h : ℝ) (hh : 0 ≤ h)
    (χ φ : GlobalTest n) (α δ : List (Fin n)) (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hχ : ∀ β : List (Fin n), β.length ≤ α.length → h ^ β.length * ‖testJetTop χ β‖ ≤ K)
    (hφ : ∀ γ : List (Fin n), γ.length ≤ α.length + δ.length - 1 →
      h ^ γ.length * ‖testJetLp φ γ‖ ≤ M) :
    h ^ (α.length + δ.length) *
      ‖testJetLp (productTest χ (jetTest φ δ)) α - testJetTop χ [] • testJetLp φ (α ++ δ)‖ ≤
        ((derivativeSplits α).tail.length : ℝ) * K * M := by
  rw [← testJetLp_jetTest φ δ α, testJetLp_product_commutator]
  have hterms (q : List (Fin n) × List (Fin n)) (hq : q ∈ (derivativeSplits α).tail) :
      h ^ (α.length + δ.length) * ‖testJetTop χ q.1 • testJetLp (jetTest φ δ) q.2‖ ≤ K * M := by
    rw [testJetLp_jetTest]
    have hl := derivativeSplits_length (List.mem_of_mem_tail hq)
    have hp : h ^ (α.length + δ.length) = h ^ q.1.length * h ^ (q.2 ++ δ).length := by
      rw [← pow_add]
      congr 1
      simp only [List.length_append]
      omega
    calc
      _ ≤ h ^ (α.length + δ.length) * (‖testJetTop χ q.1‖ * ‖testJetLp φ (q.2 ++ δ)‖) :=
        mul_le_mul_of_nonneg_left (Lp.norm_smul_le _ _) (pow_nonneg hh _)
      _ = (h ^ q.1.length * ‖testJetTop χ q.1‖) *
          (h ^ (q.2 ++ δ).length * ‖testJetLp φ (q.2 ++ δ)‖) := by rw [hp]; ring
      _ ≤ K * M := mul_le_mul (hχ q.1 (by omega)) (hφ (q.2 ++ δ) (tail_split_state_order α δ q hq))
        (mul_nonneg (pow_nonneg hh _) (norm_nonneg _)) hK
  exact (scaled_list_sum_norm_bound (derivativeSplits α).tail _ _ (K * M) (pow_nonneg hh _) hterms).trans_eq (by ring)

end WeightedCalderon.Friedrichs
