module
public import FiniteLipschitzEnvelope
/-! Exact signed-diagonal charts for finite unions of local coordinate orthants.
The height is a finite min/max of actual affine functions and is globally
Lipschitz. Codex AI; Mathlib linear equivalences and
finite Lipschitz envelopes reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

def signedNormalShear {n : ℕ} (s : Fin (n+1) → ℝ)
    (hs : ∀ j, (s j)^2 = 1) :
    (Fin (n+1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => ((fun j => x j.castSucc -
        s j.castSucc * s (Fin.last n) * x (Fin.last n)),
        s (Fin.last n) * x (Fin.last n))
    invFun := fun z => Fin.lastCases (s (Fin.last n) * z.2)
      (fun j => z.1 j + s j.castSucc * z.2)
    map_add' := by intro x y; ext j <;> simp <;> ring
    map_smul' := by intro c x; ext j <;> simp <;> ring
    left_inv := by
      intro x
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.lastCases_last]
        calc
          _ = (s (Fin.last n))^2 * x (Fin.last n) := by ring
          _ = _ := by rw [hs (Fin.last n)]; ring
      · simp only [Fin.lastCases_castSucc]
        ring
    right_inv := by
      intro z
      apply Prod.ext
      · funext j
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        calc
          _ = z.1 j + s j.castSucc * z.2 -
              s j.castSucc * ((s (Fin.last n))^2 * z.2) := by ring
          _ = _ := by rw [hs (Fin.last n)]; ring
      · simp only [Fin.lastCases_last]
        calc
          _ = (s (Fin.last n))^2 * z.2 := by ring
          _ = _ := by rw [hs (Fin.last n)]; ring }

def signedConstraintHeight {n : ℕ} (s x : Fin (n+1) → ℝ)
    (j : Fin (n+1)) : (Fin n → ℝ) → ℝ :=
  Fin.lastCases (fun _ => s (Fin.last n) * x (Fin.last n))
    (fun k z => s k.castSucc * x k.castSucc - s k.castSucc * z k) j

theorem signedConstraintHeight_lipschitz {n : ℕ} (s x : Fin (n+1) → ℝ)
    (j : Fin (n+1)) :
    ∃ K : NNReal, LipschitzWith K (signedConstraintHeight s x j) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · refine ⟨0, ?_⟩
    simpa only [signedConstraintHeight, Fin.lastCases_last] using
      (LipschitzWith.const (s (Fin.last n) * x (Fin.last n)) :
        LipschitzWith 0 (fun _ : Fin n → ℝ => s (Fin.last n) * x (Fin.last n)))
  · let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      s k.castSucc • ContinuousLinearMap.proj k
    refine ⟨0 + ‖L‖₊, ?_⟩
    simpa [signedConstraintHeight, L] using
      (LipschitzWith.const (s k.castSucc * x k.castSucc)).sub L.lipschitzWith

theorem signedConstraintHeight_lt_iff {n : ℕ} (s : Fin (n+1) → ℝ)
    (hs : ∀ j, (s j)^2 = 1) (x y : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    signedConstraintHeight s x j (signedNormalShear s hs y).1 <
        (signedNormalShear s hs y).2 ↔ 0 < s j * (y j - x j) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [signedConstraintHeight, signedNormalShear, Fin.lastCases_last]
    change s (Fin.last n) * x (Fin.last n) <
        s (Fin.last n) * y (Fin.last n) ↔ _
    constructor <;> intro h <;> nlinarith
  · simp only [signedConstraintHeight, signedNormalShear, Fin.lastCases_castSucc]
    change s k.castSucc * x k.castSucc -
        s k.castSucc * (y k.castSucc -
          s k.castSucc * s (Fin.last n) * y (Fin.last n)) <
        s (Fin.last n) * y (Fin.last n) ↔ _
    have hsq := hs k.castSucc
    have heq : s k.castSucc * (s k.castSucc * s (Fin.last n) * y (Fin.last n)) =
        s (Fin.last n) * y (Fin.last n) := by
      calc
        _ = (s k.castSucc)^2 * (s (Fin.last n) * y (Fin.last n)) := by ring
        _ = _ := by rw [hsq]; ring
    constructor <;> intro h <;> nlinarith

/-- Every finite Boolean union of consistent signed coordinate orthants is
literally a strict epigraph in ONE continuous linear chart, with a genuinely
Lipschitz height and the vertex lying on its graph. -/
theorem exists_signed_orthant_lipschitz_graph
    {n : ℕ} {I : Type*} (u : Finset I) (hu : u.Nonempty)
    (t : I → Finset (Fin (n+1))) (ht : ∀ i ∈ u, (t i).Nonempty)
    (s : Fin (n+1) → ℝ) (hs : ∀ j, (s j)^2 = 1)
    (x : Fin (n+1) → ℝ) :
    ∃ (K : NNReal) (g : (Fin n → ℝ) → ℝ), LipschitzWith K g ∧
      (signedNormalShear s hs x).2 = g (signedNormalShear s hs x).1 ∧
      ∀ y, (∃ i ∈ u, ∀ j ∈ t i, 0 < s j * (y j - x j)) ↔
        g (signedNormalShear s hs y).1 < (signedNormalShear s hs y).2 := by
  classical
  obtain ⟨K, g, hg, hread⟩ := exists_finite_lipschitz_union_height u hu t ht
    (fun _ j => signedConstraintHeight s x j)
    (fun _ _ j _ => signedConstraintHeight_lipschitz s x j)
  have hAll (y : Fin (n+1) → ℝ) :
      (∃ i ∈ u, ∀ j ∈ t i, 0 < s j * (y j - x j)) ↔
        g (signedNormalShear s hs y).1 < (signedNormalShear s hs y).2 := by
    rw [← hread]
    simp only [signedConstraintHeight_lt_iff]
  have hvertex (j : Fin (n+1)) :
      signedConstraintHeight s x j (signedNormalShear s hs x).1 =
        (signedNormalShear s hs x).2 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [signedConstraintHeight, signedNormalShear]
    · simp only [signedConstraintHeight, signedNormalShear, Fin.lastCases_castSucc]
      change s k.castSucc * x k.castSucc -
        s k.castSucc * (x k.castSucc -
          s k.castSucc * s (Fin.last n) * x (Fin.last n)) =
        s (Fin.last n) * x (Fin.last n)
      calc
        _ = (s k.castSucc)^2 * (s (Fin.last n) * x (Fin.last n)) := by ring
        _ = _ := by rw [hs k.castSucc]; ring
  have hcut (z : ℝ) : (signedNormalShear s hs x).2 < z ↔
      g (signedNormalShear s hs x).1 < z := by
    rw [← hread]
    simp only [hvertex]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := hu
      exact ⟨i, hi, fun _ _ => hz⟩
    · rintro ⟨i, hi, hz⟩
      obtain ⟨j, hj⟩ := ht i hi
      exact hz j hj
  refine ⟨K, g, hg, ?_, hAll⟩
  exact le_antisymm
    (le_of_not_gt (fun h => (lt_irrefl _ ((hcut _).mpr h))))
    (le_of_not_gt (fun h => (lt_irrefl _ ((hcut _).mp h))))
end WeightedCalderon.ObservationGeometry
