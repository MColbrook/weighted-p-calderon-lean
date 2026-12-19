module
public import BoundedHolderBanachSpace
/-! Exact full bounded Holder carrier: the closed-graph model contains every
bounded continuous function with the literal Holder estimate. No density or
completion of smooth functions is used. New proof: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v
variable (X : Type u) [MetricSpace X]
variable (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_normalized_holder_difference (a : ℝ) (f : X → E)
    (hf : Continuous f) :
    Continuous (fun p : HolderOffDiagonal X =>
      ((dist p.val.1 p.val.2)^a)⁻¹ • (f p.val.1-f p.val.2)) := by
  have hd : Continuous (fun p : HolderOffDiagonal X => dist p.val.1 p.val.2) :=
    continuous_subtype_val.fst.dist continuous_subtype_val.snd
  have hr : Continuous (fun p : HolderOffDiagonal X => (dist p.val.1 p.val.2)^a) :=
    hd.rpow_const (fun p => Or.inl (dist_ne_zero.mpr p.property))
  have hi := hr.inv₀ (fun p => (Real.rpow_pos_of_pos
    (dist_pos.mpr p.property) a).ne')
  exact hi.smul ((hf.comp continuous_subtype_val.fst).sub
    (hf.comp continuous_subtype_val.snd))

def holder0OfBounds (a : ℝ) (f : X → E) (hf : Continuous f)
    (C0 C1 : ℝ) (hC0 : 0≤C0) (hC1 : 0≤C1)
    (h0 : ∀ x, ‖f x‖≤C0)
    (h1 : ∀ x y, ‖f x-f y‖≤C1*(dist x y)^a) : Holder0 X E a := by
  let f0 : X →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup f hf C0 h0
  let q : HolderOffDiagonal X → E := fun p =>
    ((dist p.val.1 p.val.2)^a)⁻¹ • (f p.val.1-f p.val.2)
  have hq : ∀ p, ‖q p‖≤C1 := by
    intro p
    let c := (dist p.val.1 p.val.2)^a
    have hc : 0<c := Real.rpow_pos_of_pos (dist_pos.mpr p.property) a
    change ‖c⁻¹ • (f p.val.1-f p.val.2)‖≤C1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le)]
    calc
      c⁻¹*‖f p.val.1-f p.val.2‖ ≤ c⁻¹*(C1*c) :=
        mul_le_mul_of_nonneg_left (h1 _ _) (inv_nonneg.mpr hc.le)
      _ = C1 := by field_simp
  let q0 : HolderOffDiagonal X →ᵇ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup q
      (continuous_normalized_holder_difference X E a f hf) C1 hq
  refine ⟨(f0,q0),?_⟩
  intro p
  change (dist p.val.1 p.val.2)^a •
    (((dist p.val.1 p.val.2)^a)⁻¹ • (f p.val.1-f p.val.2)) =
      f p.val.1-f p.val.2
  rw [smul_smul,mul_inv_cancel₀
    (Real.rpow_pos_of_pos (dist_pos.mpr p.property) a).ne',one_smul]

@[simp] theorem holder0OfBounds_value (a : ℝ) (f : X → E) (hf : Continuous f)
    (C0 C1 : ℝ) (hC0 : 0≤C0) (hC1 : 0≤C1)
    (h0 : ∀ x, ‖f x‖≤C0)
    (h1 : ∀ x y, ‖f x-f y‖≤C1*(dist x y)^a) :
    holder0Value X E (holder0OfBounds X E a f hf C0 C1 hC0 hC1 h0 h1)=f := rfl

theorem holder0OfBounds_norm_le (a : ℝ) (f : X → E) (hf : Continuous f)
    (C0 C1 : ℝ) (hC0 : 0≤C0) (hC1 : 0≤C1)
    (h0 : ∀ x, ‖f x‖≤C0)
    (h1 : ∀ x y, ‖f x-f y‖≤C1*(dist x y)^a) :
    ‖holder0OfBounds X E a f hf C0 C1 hC0 hC1 h0 h1‖≤ max C0 C1 := by
  apply max_le
  · exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hC0 h0).trans
      (le_max_left _ _)
  · exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
      (continuous_normalized_holder_difference X E a f hf) hC1 (by
        intro p
        have hc : 0<(dist p.val.1 p.val.2)^a :=
          Real.rpow_pos_of_pos (dist_pos.mpr p.property) a
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le)]
        calc
          _ ≤ ((dist p.val.1 p.val.2)^a)⁻¹*(C1*(dist p.val.1 p.val.2)^a) :=
            mul_le_mul_of_nonneg_left (h1 _ _) (inv_nonneg.mpr hc.le)
          _ = C1 := by field_simp)).trans
      (le_max_right _ _)

theorem exists_holder0_iff_full_bounded_holder (a : ℝ) (f : X → E) :
    (∃ F : Holder0 X E a, holder0Value X E F=f) ↔
      Continuous f ∧ ∃ C : ℝ, 0≤C ∧
        (∀ x, ‖f x‖≤C) ∧
        (∀ x y, ‖f x-f y‖≤C*(dist x y)^a) := by
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨F.val.1.continuous,‖F‖,norm_nonneg F,
      holder0_value_bound X E F,holder0_difference_bound X E F⟩
  · rintro ⟨hf,C,hC,h0,h1⟩
    exact ⟨holder0OfBounds X E a f hf C C hC hC h0 h1,rfl⟩

end WeightedCalderon.HolderBanach
end
